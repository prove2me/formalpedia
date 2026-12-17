-- Prove2me | Theorems.hex_50.hex_d7.Thm_MultiunitProphetEVT_U_tendsto_atTop_of_pos
-- name    : MultiunitProphetEVT.U_tendsto_atTop_of_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:34:33.596954+00:00
-- url     : https://prove2.me/theorems/50d7a440-ad87-5cc3-adf7-5244b392ed74
-- title:
--   Fréchet domain: $U(n)\to\infty$
-- statement:
--   Let $F$ be a distribution in the max-domain of attraction $D_\gamma$ with $\gamma>0$ (Fréchet case). Then $F$ has an infinite right end-point, and the high quantile diverges:
--
--   $$U(n)=F^{\leftarrow}\Big(1-\frac1n\Big)\longrightarrow\infty\qquad(n\to\infty).$$
--
--   The paper uses this in the proof of Theorem 4.4 ("If $\gamma\in(0,1)$, then $U(n)\to\infty$"): it turns the limit $(V^{dp}-V^{ce})/(k^{-\gamma}U(n))\to\ell_k>0$ into divergence of the CE regret.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, proof of Proposition 6.3, p. 12 (PDF 12): 'Since γ ∈ (0,1), we have x* = ∞', and proof of Theorem 4.4, p. 11 (PDF 30): 'If γ ∈ (0,1), then U(n) → ∞ as n → ∞'.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem U_tendsto_atTop_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Tendsto (fun n : ℕ => U μ n) atTop atTop := by sorry

end MultiunitProphetEVT
