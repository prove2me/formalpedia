-- Prove2me | Theorems.hex_a5.hex_11.Thm_Formalism_MainNotions_G_ExtremalProjector_idxOf_append_second
-- name    : Formalism.MainNotions.G.ExtremalProjector.idxOf_append_second
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:08:48.47606+00:00
-- url     : https://prove2.me/theorems/a511a87c-206f-59d3-a657-8790c951a039
-- title:
--   Extremal Projector: idx Of append second
-- statement:
--   The Extremal Projector construction uses the idx Of append second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean#L26-L29

import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {α : Type*} [BEq α] [LawfulBEq α]

theorem Formalism.MainNotions.G.ExtremalProjector.idxOf_append_second (l1 l2 : List α) (x y : α) (hxy : x ≠ y) (hy : y ∉ l1) :
    (l1 ++ x :: y :: l2).idxOf y = l1.length + 1 := by sorry
