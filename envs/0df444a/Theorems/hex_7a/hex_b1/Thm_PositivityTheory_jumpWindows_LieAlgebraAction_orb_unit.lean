-- Prove2me | Theorems.hex_7a.hex_b1.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_orb_unit
-- name    : PositivityTheory.jumpWindows.LieAlgebraAction.orb_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:31:04.298131+00:00
-- url     : https://prove2.me/theorems/7ab15f73-634b-51f6-8ad2-0e2628ce9670
-- title:
--   Lie Algebra Action: orb unit
-- statement:
--   The Lie Algebra Action construction uses the orb unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L68-L70

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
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
open PositivityTheory.jumpWindows.LieAlgebraAction
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
omit [Fintype ι]

theorem PositivityTheory.jumpWindows.LieAlgebraAction.orb_unit (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) (v : X) {M : LieI ι a} (hM : IsUnit (Matrix.of M)) :
    orb ρ v M = ρ hM.unit v := by sorry
