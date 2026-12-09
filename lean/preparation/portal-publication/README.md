# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bar-Lev’s universal hyperbolic bound conjecture for two-file retrieval

## Original statement

    Let $\mathbb F_q$ be any finite field. Let $s_1,s_2\ge 1$ be integers with $\max\{s_1,s_2\}\ge 2$, put $k=s_1+s_2$, and let $n\ge k$. For any rank-$k$ matrix $G=[g_1,\ldots,g_n]\in\mathbb F_q^{k\times n}$, set
    $$F_1=\operatorname{span}_{\mathbb F_q}(e_1,\ldots,e_{s_1}),\qquad F_2=\operatorname{span}_{\mathbb F_q}(e_{s_1+1},\ldots,e_k),$$
    where $e_1,\ldots,e_k$ are the standard basis vectors. Draw $J_1,J_2,\ldots$ independently and uniformly from $\{1,\ldots,n\}$ with replacement. Let $\tau_i(G)$ be the first draw count $t\ge 0$ for which
    $$F_i\subseteq\operatorname{span}_{\mathbb F_q}\{g_{J_1},\ldots,g_{J_t}\},$$
    and write $E_i(G)=\mathbb E[\tau_i(G)]$. Does every such $G$ satisfy
    $$\frac{s_1}{E_1(G)}+\frac{s_2}{E_2(G)}\le 1\,?$$

## Source or original work

    Daniella Bar-Lev. Coded Information Retrieval for Block-Structured DNA-Based Data Storage. arXiv:2603.17154v2, 19 July 2026. DOI 10.48550/arXiv.2603.17154. Section V-B, Conjecture 1 (Universal hyperbolic bound), equation (32), printed and PDF p. 27. Section II-A, pp. 5–6, Definitions 1 and 3 and equation (2). Section VIII, p. 40, lists the conjecture as open.

## Definitions and assumptions

    Each physical column index has probability $1/n$ on every draw, so identical columns at distinct indices contribute their separate probabilities. The generator may have repeated, mixed, or zero columns, subject to rank $k$. A file is recovered when the sampled span contains all of its coordinate basis vectors. Full row rank ensures that sampling all column indices recovers both files, so each stopping time is almost surely finite with finite expectation.
