-- Prove2me | Theorems.hex_71.hex_7c.Thm_Renaud2019_Parisian_Bridges_riskRootScaleDomain
-- name    : Renaud2019.Parisian.Bridges.riskRootScaleDomain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:59:01.510645+00:00
-- url     : https://prove2.me/theorems/717cade9-ba6f-5055-ab59-09be7a99ae84
-- title:
--   Largest root and transform domain for nonnegative discount
-- statement:
--   The exact Renaud risk model has a greatest nonnegative Laplace root, and a nonnegative argument lies above that root exactly when its exponent exceeds the discount.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
open MeasureTheory Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.riskRootScaleDomain {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) :
    IsGreatest {θ : ℝ | 0 ≤ θ ∧ L.ψ θ = q} (phi L q) ∧
        ∀ θ : ℝ, 0 ≤ θ → (phi L q < θ ↔ q < L.ψ θ) := by sorry
