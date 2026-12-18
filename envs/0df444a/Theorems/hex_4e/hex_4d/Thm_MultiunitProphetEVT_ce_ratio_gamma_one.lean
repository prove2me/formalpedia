-- Prove2me | Theorems.hex_4e.hex_4d.Thm_MultiunitProphetEVT_ce_ratio_gamma_one
-- name    : MultiunitProphetEVT.ce_ratio_gamma_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:33:49.533438+00:00
-- url     : https://prove2.me/theorems/4e4db0c5-5843-5439-a009-05412a3c0187
-- title:
--   CE ratio at $\gamma=1$ with finite mean: $apx_k(F)=k/(k+1)$
-- statement:
--   Let $F$ be a continuous distribution on $[0,\infty)$ with finite mean in the max-domain of attraction $D_1$. Then for every $k\ge1$ the certainty-equivalent heuristic satisfies
--
--   $$\lim_{n\to\infty}\frac{V^{ce}(n,k)}{\mu_{n,k}}=\frac{k}{k+1},$$
--
--   where $V^{ce}$ is the CE value of recursion (8) and $\mu_{n,k}$ the prophet value.
--
--   This is the corrected $\gamma=1$ value of Theorem 4.1. The paper states $apx_k(F)=1$ for all $\gamma\notin(0,1)$, relying on the claim that $\gamma\ge1$ forces an infinite mean. For finite-mean laws with $\gamma=1$ both values are dominated by rare large rewards. The CE rule accepts with probability $j/t$, so its accepted times form a uniformly random $k$-subset, which captures a fraction $k/(k+1)$ of the dominant term $n\int_{U(n)}^\infty\bar F$. The value $k/(k+1)$ is also the $\gamma\to1^-$ limit of formula (9).
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 4.1, p. 8 (PDF 8), eq. (9), corrected at γ = 1 (see the mission discussion); cf. Table 1 at γ* = 0.999.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem ce_ratio_gamma_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ceVal μ n k / prophetVal μ n k) atTop
      (nhds ((k : ℝ) / ((k : ℝ) + 1))) := by sorry

end MultiunitProphetEVT
