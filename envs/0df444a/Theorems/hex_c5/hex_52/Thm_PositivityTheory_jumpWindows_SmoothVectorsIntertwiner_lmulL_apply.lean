-- Prove2me | Theorems.hex_c5.hex_52.Thm_PositivityTheory_jumpWindows_SmoothVectorsIntertwiner_lmulL_apply
-- name    : PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.lmulL_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:24:42.907146+00:00
-- url     : https://prove2.me/theorems/c5524cdc-a93b-5450-8882-473bfde4f48b
-- title:
--   Smooth Vectors Intertwiner: lmul L apply
-- statement:
--   The Smooth Vectors Intertwiner construction uses the lmul L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/SmoothVectorsIntertwiner.lean#L41-L42

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_d2.hex_cc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_SmoothVectorsIntertwiner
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
open PositivityTheory.jumpWindows.SmoothVectorsIntertwiner
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem PositivityTheory.jumpWindows.SmoothVectorsIntertwiner.lmulL_apply (B : Matrix (Fin a) (Fin a) (ι → ℂ)) (M : LieI ι a) :
    lmulL B M = Matrix.of.symm (B * Matrix.of M) := by sorry
