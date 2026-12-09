-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Resource.VandermondeHyperbolicRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Resource.VandermondeHyperbolicRefutation.result
  intro model
  exact h model.carrier model.field model.finite
