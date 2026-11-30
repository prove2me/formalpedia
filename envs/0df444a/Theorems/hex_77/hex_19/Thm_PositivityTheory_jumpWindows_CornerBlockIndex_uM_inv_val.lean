-- Prove2me | Theorems.hex_77.hex_19.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_uM_inv_val
-- name    : PositivityTheory.jumpWindows.CornerBlockIndex.uM_inv_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:45:13.08665+00:00
-- url     : https://prove2.me/theorems/77193223-004e-58f6-a3f1-19a3c0c408c2
-- title:
--   Corner Block Index: u M inv val
-- statement:
--   The Corner Block Index construction uses the u M inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlockIndexEqCornerIff.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlockIndexEqCornerIff.lean#L119-L121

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

theorem PositivityTheory.jumpWindows.CornerBlockIndex.uM_inv_val (hm : m + 1 < a) {x : V ι a m} (hx : x ∈ O ι hm) :
    (uM hm x)⁻¹.val = Matrix.of (sI hm x) := by sorry
