-- Prove2me | Theorems.hex_58.hex_b4.Thm_PositivityTheory_jumpWindows_LieAlgebraAction_isUnit_lm
-- name    : PositivityTheory.jumpWindows.LieAlgebraAction.isUnit_lm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:10.241898+00:00
-- url     : https://prove2.me/theorems/58b40b1e-8c9d-5d59-98d8-1846a4d715da
-- title:
--   Lie Algebra Action: is Unit lm
-- statement:
--   The Lie Algebra Action construction uses the is Unit lm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean#L55-L57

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

theorem PositivityTheory.jumpWindows.LieAlgebraAction.isUnit_lm {M : LieI ι a} (hM : IsUnit (Matrix.of M)) : IsUnit (lm M) := by sorry
