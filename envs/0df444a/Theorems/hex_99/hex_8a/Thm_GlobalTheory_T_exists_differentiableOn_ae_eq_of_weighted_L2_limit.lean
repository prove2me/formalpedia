-- Prove2me | Theorems.hex_99.hex_8a.Thm_GlobalTheory_T_exists_differentiableOn_ae_eq_of_weighted_L2_limit
-- name    : GlobalTheory.T.exists_differentiableOn_ae_eq_of_weighted_L2_limit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:28:06.959144+00:00
-- url     : https://prove2.me/theorems/998a9e38-d7b3-5adc-a68a-63e0b515d68e
-- title:
--   T: exists differentiable On ae eq of weighted L2 limit
-- statement:
--   The T construction uses the exists differentiable On ae eq of weighted L2 limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHoloAeEqStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHoloAeEqStatement.lean#L10-L11

import Mathlib
import Definitions.hex_53.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHoloAeEq
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_1a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHoloAeEqStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_differentiableOn_ae_eq_of_weighted_L2_limit : ∀ (n : ℕ) (W : Set (V n)) (ρ : V n → ℝ) (u : ℕ → V n → ℂ) (f : V n → ℂ), IsOpen W → ContinuousOn ρ W → (∀ v ∈ W, 0 < ρ v) → (∀ m, DifferentiableOn ℂ (u m) W) → AEMeasurable f (volume.restrict W) → Tendsto (fun m => ∫⁻ v in W, ENNReal.ofReal (‖f v - u m v‖ ^ 2 * ρ v)) atTop (𝓝 0) → ∃ g : V n → ℂ, DifferentiableOn ℂ g W ∧ g =ᵐ[volume.restrict W] f := by sorry
