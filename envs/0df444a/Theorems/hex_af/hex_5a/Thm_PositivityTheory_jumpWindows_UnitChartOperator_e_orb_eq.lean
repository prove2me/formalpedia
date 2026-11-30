-- Prove2me | Theorems.hex_af.hex_5a.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_orb_eq
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_orb_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:19.15656+00:00
-- url     : https://prove2.me/theorems/af5a4e21-4930-58ee-88cb-8961d5a7a01b
-- title:
--   Unit Chart Operator: e orb eq
-- statement:
--   The Unit Chart Operator construction uses the e orb eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L448-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L448-L450

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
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

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_orb_eq (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) (w : X) (M : LieI ι a) :
    orb ρ w M = unitChartOperator ρ M w := by sorry
