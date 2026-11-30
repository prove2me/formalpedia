-- Prove2me | Theorems.hex_55.hex_c8.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_block_index_eq_corner_iff
-- name    : PositivityTheory.jumpWindows.CornerBlockIndex.block_index_eq_corner_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:45:18.214599+00:00
-- url     : https://prove2.me/theorems/55c81eae-bd65-55bf-9a5c-5c8be5a422dd
-- title:
--   Corner Block Index: block index eq corner iff
-- statement:
--   The Corner Block Index construction uses the block index eq corner iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlockIndexEqCornerIff.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlockIndexEqCornerIff.lean#L56-L65

import Definitions.hex_af.hex_8a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_RowS
import Definitions.hex_ae.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlockIndexEqCornerIff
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

theorem PositivityTheory.jumpWindows.CornerBlockIndex.block_index_eq_corner_iff (hm : m + 1 < a) (t : UnipotentBlockColumnIndex a (m + 1) (m + 1)) : t = t0 hm ↔ t.1.1 = mm hm := by sorry
