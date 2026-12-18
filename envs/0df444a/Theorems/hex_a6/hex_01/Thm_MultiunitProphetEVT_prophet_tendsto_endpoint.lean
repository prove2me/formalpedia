-- Prove2me | Theorems.hex_a6.hex_01.Thm_MultiunitProphetEVT_prophet_tendsto_endpoint
-- name    : MultiunitProphetEVT.prophet_tendsto_endpoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:31:03.230043+00:00
-- url     : https://prove2.me/theorems/a6019244-421d-58c6-bef9-b3ed4eb64c6d
-- title:
--   Prophet value with a finite end-point: $\mu_{n,k}\to kx^*$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ with finite right end-point $x^*=\inf\{x:F(x)=1\}$, and let $k\ge0$. Let $\mu_{n,k}=\mathbb E\big[\sum_{j=0}^{k-1}X_{n-j:n}\big]$ be the prophet value of eq. (5), the expected sum of the $k$ largest of $n$ i.i.d. draws from $F$. Then
--
--   $$\lim_{n\to\infty}\mu_{n,k}=k\,x^*.$$
--
--   This is the leading term of the third line of Theorem 6.10 (the case $\gamma<0$, where $\mu_{n,k}=kx^*-O(x^*-F^{\leftarrow}(1-1/n))$). Only the leading term is needed in the proofs of Theorems 3.1 and 4.1 for $\gamma<0$, where the online values $V^{dp}(n,k)$ and $V^{ce}(n,k)$ also tend to $kx^*$, so both ratios tend to $1$. The leading term holds for every law with a finite end-point, without the extreme value condition.
--
--   **Formalization Note.** "Over $\mathbb R_+$" is `μ (Iio 0) = 0`, and the end-point is a real `xs` with `IsRightEndpoint μ xs`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 6.10, third line (PDF p. 16), leading term; used in Appendix A.1, proof of Theorem 3.1, Step 2 (PDF p. 20): 'The γ < 0 Proposition 6.4 gives the same leading term kx* for V^dp(n,k) ... Dividing again yields V^dp(n,k)/µ_{n,k} = 1 + o(1)'.

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Prophet value at a finite end-point.** For a law over `ℝ₊` with finite right end-point
`x*`, `µ_{n,k} → k x*`. -/
theorem prophet_tendsto_endpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (xs : ℝ) (hxs : IsRightEndpoint μ xs) (k : ℕ) :
    Tendsto (fun n : ℕ => prophetVal μ n k) atTop (nhds (k * xs)) := by sorry

end MultiunitProphetEVT
