-- Prove2me | Theorems.hex_c7.hex_db.Thm_P2M_PositivityTheory_jumpWindows_UnitChartOperator_e_mulI_cont__05f15422348b
-- name    : P2M_PositivityTheory_jumpWindows_UnitChartOperator_e_mulI_cont__05f15422348b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:04.978854+00:00
-- url     : https://prove2.me/theorems/c7dbc870-5574-551f-8a74-521ebf8adccf
-- title:
--   P2 M Positivity Theory jump Windows Unit Chart Operator e mul I cont  05f15422348b: P2 M Positivity Theory jump Windows Unit Chart Operator e mul I cont  05f15422348b
-- statement:
--   The P2 M Positivity Theory jump Windows Unit Chart Operator e mul I cont  05f15422348b construction uses the P2 M Positivity Theory jump Windows Unit Chart Operator e mul I cont  05f15422348b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L497-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L497-L499

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {V : Type}

theorem P2M_PositivityTheory_jumpWindows_UnitChartOperator_e_mulI_cont__05f15422348b {Y : Type} [TopologicalSpace Y] {f g : Y → LieI ι a} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun y => mulI (f y) (g y)) := by sorry

alias «PositivityTheory».«jumpWindows».«UnitChartOperator».«e_mulI_cont'» := P2M_PositivityTheory_jumpWindows_UnitChartOperator_e_mulI_cont__05f15422348b
