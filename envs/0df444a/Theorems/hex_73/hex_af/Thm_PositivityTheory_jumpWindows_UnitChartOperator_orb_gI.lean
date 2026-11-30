-- Prove2me | Theorems.hex_73.hex_af.Thm_PositivityTheory_jumpWindows_UnitChartOperator_orb_gI
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.orb_gI
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:15.285689+00:00
-- url     : https://prove2.me/theorems/73af3908-3352-5451-9efa-faa1d83f2d44
-- title:
--   Unit Chart Operator: orb g I
-- statement:
--   The Unit Chart Operator construction uses the orb g I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L189-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L189-L193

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.orb_gI (g : GL (Fin a) (ι → ℂ)) (v : X) : orb ρ v (gI g) = ρ g v := by sorry
