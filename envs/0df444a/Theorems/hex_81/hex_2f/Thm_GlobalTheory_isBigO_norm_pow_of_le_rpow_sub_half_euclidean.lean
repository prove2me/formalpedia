-- Prove2me | Theorems.hex_81.hex_2f.Thm_GlobalTheory_isBigO_norm_pow_of_le_rpow_sub_half_euclidean
-- name    : GlobalTheory.isBigO_norm_pow_of_le_rpow_sub_half_euclidean
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:01.448665+00:00
-- url     : https://prove2.me/theorems/812fd3ac-6299-5c85-bfa5-fc919ae712ab
-- title:
--   Global Theory: is Big O norm pow of le rpow sub half euclidean
-- statement:
--   The Global Theory construction uses the is Big O norm pow of le rpow sub half euclidean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/HolomorphicIsBigOOfHalfPowerBound.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/HolomorphicIsBigOOfHalfPowerBound.lean#L73-L78

import Mathlib
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_59.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_HolomorphicIsBigOOfHalfPowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory

theorem GlobalTheory.isBigO_norm_pow_of_le_rpow_sub_half_euclidean :
    ∀ (n a : ℕ) (g : V n → ℂ) (ρ C : ℝ), 0 < n → 0 < ρ → DifferentiableOn ℂ g (Metric.ball 0 ρ) → (∀ z : V n, z ≠ 0 → ‖z‖ < ρ → ‖g z‖ ≤ C * ‖z‖ ^ ((a : ℝ) - 1 / 2)) → g =O[𝓝 0] fun z => ‖z‖ ^ a := by sorry
