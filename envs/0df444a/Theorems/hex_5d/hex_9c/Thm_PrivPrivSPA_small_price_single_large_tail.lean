-- Prove2me | Theorems.hex_5d.hex_9c.Thm_PrivPrivSPA_small_price_single_large_tail
-- name    : PrivPrivSPA.small_price_single_large_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:19:48.982218+00:00
-- url     : https://prove2.me/theorems/5d9c88a2-4df6-56c6-b4c2-7476384ee957
-- title:
--   Small revenue permits at most one substantial upper bid tail
-- statement:
--   For independent bid coordinates with integrable nonnegative second price and for positive $t,\gamma$, if the expected price is below $t\gamma^2$, there is a bidder $k$ for whom $$\Pr(b_j\ge t)<\gamma\qquad(j\ne k).$$
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix F, Proposition 4.2, pp. 40–43. Quantitative reformulation of the threshold deviation and symmetry arguments.

import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
open PrivPrivSPA ProbabilityTheory MeasureTheory

theorem PrivPrivSPA.small_price_single_large_tail {N : ℕ} [Nonempty (Fin N)] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : Ω → Fin N → ℝ) (hb : Measurable b) (hind : iIndepFun (fun i ω => b ω i) μ)
    (hnon : ∀ᵐ ω ∂μ, 0 ≤ secmax (b ω)) (hi : Integrable (fun ω => secmax (b ω)) μ)
    (t γ : ℝ) (ht : 0 < t) (hγ : 0 < γ) (hsmall : (∫ ω, secmax (b ω) ∂μ) < t*γ^2) :
    ∃ k : Fin N, ∀ j ≠ k, μ.real {ω | t ≤ b ω j} < γ := by sorry
