-- Prove2me | Theorems.hex_8e.hex_97.Thm_GlobalTheory_T_lintegral_sublevel_tail_le_of_finite
-- name    : GlobalTheory.T.lintegral_sublevel_tail_le_of_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:43:22.026548+00:00
-- url     : https://prove2.me/theorems/8e9731e0-dc6e-52bc-9bcc-699e1a2a2299
-- title:
--   T: lintegral sublevel tail le of finite
-- statement:
--   The T construction uses the lintegral sublevel tail le of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralSublevelTailLeOfFiniteStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralSublevelTailLeOfFiniteStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ed.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSublevelTailLeOfFinite
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_0a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSublevelTailLeOfFiniteStatement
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

theorem GlobalTheory.T.lintegral_sublevel_tail_le_of_finite : ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) (g : Y → ℝ≥0∞) (x : Y → ℝ), Measurable x → ∫⁻ y, g y ∂μ < ⊤ → Measurable g → ∀ ε : ℝ≥0∞, 0 < ε → ∃ T0 : ℝ, ∀ T, T0 ≤ T → ∫⁻ y in {y | x y ≤ -T + 1}, g y ∂μ ≤ ε := by sorry
