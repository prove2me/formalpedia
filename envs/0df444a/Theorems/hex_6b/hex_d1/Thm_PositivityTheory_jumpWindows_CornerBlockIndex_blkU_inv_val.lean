-- Prove2me | Theorems.hex_6b.hex_d1.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_blkU_inv_val
-- name    : PositivityTheory.jumpWindows.CornerBlockIndex.blkU_inv_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:26:23.457875+00:00
-- url     : https://prove2.me/theorems/6bd14667-2022-5448-b115-6919375f92e3
-- title:
--   Corner Block Index: blk U inv val
-- statement:
--   The Corner Block Index construction uses the blk U inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlkUInvVal.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlkUInvVal.lean#L62-L64

import Definitions.hex_af.hex_8a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_RowS
import Definitions.hex_67.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlkUInvVal
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.CornerBlockIndex
variable {ι : Type} {a m : ℕ}
variable [Fintype ι]

theorem PositivityTheory.jumpWindows.CornerBlockIndex.blkU_inv_val (hm : m + 1 < a) (y : V ι a m) :
    (blkU y : GL (Fin a) (ι → ℂ))⁻¹.val = 1 - Matrix.of (Lb hm y) := by sorry
