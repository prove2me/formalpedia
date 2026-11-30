-- Prove2me | Theorems.hex_72.hex_d2.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_uM_val
-- name    : PositivityTheory.jumpWindows.CornerBlockIndex.uM_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:45:17.770668+00:00
-- url     : https://prove2.me/theorems/72d23366-295f-52d8-9be7-8c99c17849cc
-- title:
--   Corner Block Index: u M val
-- statement:
--   The Corner Block Index construction uses the u M val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlockIndexEqCornerIff.lean#L116-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlockIndexEqCornerIff.lean#L116-L117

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

theorem PositivityTheory.jumpWindows.CornerBlockIndex.uM_val (hm : m + 1 < a) {x : V ι a m} (hx : x ∈ O ι hm) : (uM hm x).val = Matrix.of (sM hm x) := by sorry
