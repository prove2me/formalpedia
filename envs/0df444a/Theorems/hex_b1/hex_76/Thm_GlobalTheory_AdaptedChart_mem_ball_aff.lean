-- Prove2me | Theorems.hex_b1.hex_76.Thm_GlobalTheory_AdaptedChart_mem_ball_aff
-- name    : GlobalTheory.AdaptedChart.mem_ball_aff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:00:09.733035+00:00
-- url     : https://prove2.me/theorems/b176cefa-0491-52c9-b86c-c4ea3824fa9f
-- title:
--   Adapted Chart: mem ball aff
-- statement:
--   The Adapted Chart construction uses the mem ball aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryLocalChartExists.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryLocalChartExists.lean#L56-L59

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.AdaptedChart
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.AdaptedChart.mem_ball_aff {c z : Fin D → ℂ} {δ : ℝ} (hδ : 0 < δ) :
    (δ : ℂ)⁻¹ • (z - c) ∈ ball (0 : Fin D → ℂ) 1 ↔ z ∈ ball c δ := by sorry
