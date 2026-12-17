-- Prove2me | Theorems.hex_be.hex_ca.Thm_MultiunitProphetEVT_rightEndpoint_of_neg
-- name    : MultiunitProphetEVT.rightEndpoint_of_neg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:33:01.651666+00:00
-- url     : https://prove2.me/theorems/becad161-7b15-5ddb-bc76-4a05f0e8d599
-- title:
--   Weibull domain: finite positive right end-point and $U(n)\to x^*$
-- statement:
--   Let $F$ be a distribution on $[0,\infty)$ in the max-domain of attraction $D_\gamma$ with $\gamma<0$ (Weibull case). Then $F$ has a finite right end-point $x^*=\sup\{x:F(x)<1\}$, with $x^*>0$, $F(x^*)=1$ and $F(x)<1$ for $x<x^*$, and the high quantile converges to it:
--
--   $$U(n)=F^{\leftarrow}\Big(1-\frac1n\Big)\longrightarrow x^*\qquad(n\to\infty).$$
--
--   This is the standard fact that the Weibull domain consists of laws with a bounded upper tail. The paper uses it in the proofs of Proposition 6.4 and Theorem 3.1 to identify the leading term $kx^*$ of both $V^{dp}(n,k)$ and $\mu_{n,k}$.
--
--   **Formalization Note.** The end-point is witnessed by `IsRightEndpoint μ xs`; positivity of $x^*$ holds because $F$ is not the point mass at $0$.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.4, p. 16 (PDF 35): 'Since γ < 0, the distribution F belongs to the Weibull domain and has a finite right endpoint x*', and proof of Theorem 3.1, p. 1 (PDF 20): 'F←(1 − 1/n) → x* when n → ∞'; de Haan and Ferreira, Extreme Value Theory (2006), Theorem 1.2.1(3).

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem rightEndpoint_of_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ xs : ℝ, 0 < xs ∧ IsRightEndpoint μ xs ∧
      Tendsto (fun n : ℕ => U μ n) atTop (nhds xs) := by sorry

end MultiunitProphetEVT
