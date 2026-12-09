import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable def barLevUniformPmf (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- The iid law on sequences of physical column indices. -/
noncomputable def barLevUniformSamples (alphabet : Type*) [Fintype alphabet] [Nonempty alphabet]
    [MeasurableSpace alphabet] : Measure (ℕ → alphabet) :=
  Measure.infinitePi (fun _ => (barLevUniformPmf alphabet).toMeasure)

noncomputable def barLevPrefixSpan {K V alphabet : Type*} [Field K] [AddCommGroup V] [Module K V]
    (columns : alphabet → V) (sample : ℕ → alphabet) (time : ℕ) : Submodule K V :=
  Submodule.span K (Set.range (fun index : Fin time => columns (sample index)))

def barLevRecovered {K V alphabet : Type*} [Field K] [AddCommGroup V] [Module K V]
    (columns : alphabet → V) (file : Submodule K V) (time : ℕ)
    (sample : ℕ → alphabet) : Prop :=
  file ≤ barLevPrefixSpan columns sample time

open Classical in
noncomputable def barLevMinimumTime {Ω : Type*}
    (recovered : ℕ → Ω → Prop) (sample : Ω) : ℝ≥0∞ :=
  if found : ∃ time, recovered time sample then (Nat.find found : ℝ≥0∞) else ⊤

/-- Section II, Definition 3. The first prefix that recovers the whole file. -/
noncomputable def barLevRetrievalTime {K V alphabet : Type*} [Field K] [AddCommGroup V] [Module K V]
    (columns : alphabet → V) (file : Submodule K V) (sample : ℕ → alphabet) : ℝ≥0∞ :=
  barLevMinimumTime (barLevRecovered columns file) sample

noncomputable def barLevFirstFile (K : Type*) [Field K] (firstSize secondSize : ℕ) :
    Submodule K (Fin (firstSize + secondSize) → K) :=
  Submodule.span K ((Pi.basisFun K (Fin (firstSize + secondSize))) ''
    {index | index.val < firstSize})

noncomputable def barLevSecondFile (K : Type*) [Field K] (firstSize secondSize : ℕ) :
    Submodule K (Fin (firstSize + secondSize) → K) :=
  Submodule.span K ((Pi.basisFun K (Fin (firstSize + secondSize))) ''
    {index | firstSize ≤ index.val})

def barLevHyperbolicBound (K : Type*) [Field K] : Prop :=
  ∀ firstSize secondSize : ℕ, ∀ (_hfirst : 0 < firstSize), 0 < secondSize →
    2 ≤ max firstSize secondSize →
    ∀ length : ℕ, ∀ (_hlength : firstSize + secondSize ≤ length),
    letI : NeZero length := ⟨by omega⟩
    ∀ generator : Fin length → (Fin (firstSize + secondSize) → K),
      Matrix.rank (Matrix.of (fun row column => generator column row)) =
        firstSize + secondSize →
      (firstSize : ℝ) / (∫ sample, (barLevRetrievalTime generator
        (barLevFirstFile K firstSize secondSize) sample).toReal
        ∂barLevUniformSamples (Fin length)) +
      (secondSize : ℝ) / (∫ sample, (barLevRetrievalTime generator
        (barLevSecondFile K firstSize secondSize) sample).toReal
        ∂barLevUniformSamples (Fin length)) ≤ 1

/-- Bar-Lev, arXiv:2603.17154v2, Section V-B, Conjecture 1. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) (field : Field K) (_finite : Fintype K), @barLevHyperbolicBound K field
