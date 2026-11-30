-- Prove2me | Theorems.hex_5e.hex_7e.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_mulI_right
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.orb_mulI_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:46:19.500704+00:00
-- url     : https://prove2.me/theorems/5e7e3c25-02fa-49c6-a529-076d9627d373
-- title:
--   Unit Chart Operator: orb mul I right
-- statement:
--   The Unit Chart Operator construction uses the orb mul I right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L208-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L208-L219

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
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X))

theorem PositivityTheory.jumpWindows.UnitChartOperator.orb_mulI_right (g : GL (Fin a) (ι → ℂ)) (v : X) (M : LieI ι a) :
    orb ρ v (mulI M (gI g)) = orb ρ (ρ g v) M := by sorry
