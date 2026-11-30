-- Prove2me | Theorems.hex_64.hex_a7.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_lastE_eq
-- name    : PositivityTheory.jumpWindows.CornerBlockIndex.lastE_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:26:45.265352+00:00
-- url     : https://prove2.me/theorems/64a7cf67-33d2-5e44-bf56-5e73c7d2eb02
-- title:
--   Corner Block Index: last E eq
-- statement:
--   The Corner Block Index construction uses the last E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlkUInvVal.lean#L66-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BlkUInvVal.lean#L66-L80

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

theorem PositivityTheory.jumpWindows.CornerBlockIndex.lastE_eq {R : Type} [CommRing R] (hm : m + 1 < a) (y : UnipotentBlockColumnIndex a (m + 1) (m + 1) → R) :
    lastE (m + 1) y = y (t0 hm) := by sorry
