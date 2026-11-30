-- Prove2me | Theorems.hex_c2.hex_0c.Thm_PositivityTheory_jumpWindows_PositiveMatrixBlocks_mul_posM_apply
-- name    : PositivityTheory.jumpWindows.PositiveMatrixBlocks.mul_posM_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:38.018148+00:00
-- url     : https://prove2.me/theorems/c20ce1ae-ac75-53c6-9117-0d3696bd95b9
-- title:
--   Positive Matrix Blocks: mul pos M apply
-- statement:
--   The Positive Matrix Blocks construction uses the mul pos M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/PositiveMatrixBlocks.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/PositiveMatrixBlocks.lean#L47-L57

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_f0.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_PositiveMatrixBlocks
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
open PositivityTheory.jumpWindows.PositiveMatrixBlocks
variable {R : Type} [CommRing R] {a : ℕ}

theorem PositivityTheory.jumpWindows.PositiveMatrixBlocks.mul_posM_apply {ι : Type} [Fintype ι] (p : ι → Fin a × Fin a) (y : ι → R)
    (M : Matrix (Fin a) (Fin a) R) (i k : Fin a) :
    (M * posM p y) i k = ∑ s, if (p s).2 = k then M i (p s).1 * y s else 0 := by sorry
