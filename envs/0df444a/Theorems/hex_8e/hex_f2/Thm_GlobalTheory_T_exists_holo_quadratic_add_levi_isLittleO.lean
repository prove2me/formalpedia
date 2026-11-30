-- Prove2me | Theorems.hex_8e.hex_f2.Thm_GlobalTheory_T_exists_holo_quadratic_add_levi_isLittleO
-- name    : GlobalTheory.T.exists_holo_quadratic_add_levi_isLittleO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:30:06.289635+00:00
-- url     : https://prove2.me/theorems/8ef2a05e-8286-5408-a8a3-2786ff32376e
-- title:
--   T: exists holo quadratic add levi is Little O
-- statement:
--   The T construction uses the exists holo quadratic add levi is Little O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHoloQuadraticAddLeviIsLittleOStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHoloQuadraticAddLeviIsLittleOStatement.lean#L10-L11

import Mathlib
import Definitions.hex_2e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHoloQuadraticAddLeviIsLittleO
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_f8.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHoloQuadraticAddLeviIsLittleOStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem GlobalTheory.T.exists_holo_quadratic_add_levi_isLittleO : ∀ (n : ℕ) (φ : V n → ℝ) (p : V n), ContDiffAt ℝ 2 φ p → ∃ q : V n → ℂ, Differentiable ℂ q ∧ (fun v : V n => φ v - 2 * (q v).re - (leviV n (fun w => ((φ w : ℝ) : ℂ)) p (fun j => (v - p) j)).re) =o[𝓝 p] (fun v : V n => ‖v - p‖ ^ 2) := by sorry
