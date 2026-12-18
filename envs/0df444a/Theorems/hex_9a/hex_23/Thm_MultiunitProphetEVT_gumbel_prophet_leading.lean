-- Prove2me | Theorems.hex_9a.hex_23.Thm_MultiunitProphetEVT_gumbel_prophet_leading
-- name    : MultiunitProphetEVT.gumbel_prophet_leading
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:31:27.955943+00:00
-- url     : https://prove2.me/theorems/9a2395ad-6a5e-5a4b-8448-f201736f38bc
-- title:
--   Prophet value, Gumbel case: $\mu_{n,k}/F^{\leftarrow}(1-1/n)\to k$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ satisfying the extreme value condition with index $\gamma=0$ (Gumbel domain), and let $U(n)=F^{\leftarrow}(1-1/n)$. For every $k\ge0$ the prophet value $\mu_{n,k}=\mathbb E\big[\sum_{j=0}^{k-1}X_{n-j:n}\big]$ of eq. (5) satisfies
--
--   $$\lim_{n\to\infty}\frac{\mu_{n,k}}{U(n)}=k .$$
--
--   This is the leading term of the second line of Theorem 6.10, $\mu_{n,k}=kU(n)+a_n\sum_{r=1}^k(-\psi(r))+o(a_n)$ with $a_n=o(U(n))$. It is the form used in the proofs of Theorems 3.1 and 4.1 for $\gamma=0$ ("Hence $\mu_{n,k}=kF^{\leftarrow}(1-1/n)[1+o(1)]$"), where it is divided into $V^{dp}(n,k)\sim kU(n)$ (Proposition 6.5) and $V^{ce}(n,k)\sim kU(n)$ (Proposition 6.9).
--
--   **Formalization Note.** "Over $\mathbb R_+$" is `μ (Iio 0) = 0`, and $D_0$ is `InD μ (evdCDF 0)`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 6.10, second line (PDF p. 16), leading term; Appendix A.1, proof of Theorem 3.1, Step 2 (PDF p. 20): 'If γ = 0, then Theorem 6.10 gives µ_{n,k} = kF←(1−1/n) + a_n Σ(−ψ(r)), where a_n = o(F←(1−1/n)). Hence µ_{n,k} = kF←(1−1/n)[1+o(1)]'.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

/-- **Prophet value, Gumbel case, leading order.** For `F` over `ℝ₊` in `D_0`,
`µ_{n,k} / F←(1 − 1/n) → k`. -/
theorem gumbel_prophet_leading (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) (k : ℕ) :
    Tendsto (fun n : ℕ => prophetVal μ n k / U μ n) atTop (nhds k) := by sorry

end MultiunitProphetEVT
