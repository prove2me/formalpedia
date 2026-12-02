-- Prove2me | Theorems.hex_98.hex_db.Thm_Formalism_MainNotions_flipTwoThree_norm_bound_family_of_theorem
-- name    : Formalism.MainNotions.flipTwoThree.norm_bound_family_of_theorem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:09.608742+00:00
-- url     : https://prove2.me/theorems/98dbf2b6-db0a-5163-8bad-a7d696740171
-- title:
--   flip Two Three: norm bound family of theorem
-- statement:
--   The flip Two Three construction uses the norm bound family of theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L147-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L147-L154

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.norm_bound_family_of_theorem {eps : ℝ} (Fm : FamP eps) (C : ℝ) (h : product_first_zeroth_parts.ConclusionOnFamily Fm C)
    (hS : SettingEventually Fm) : flipTwoThree.admF6 Fm := by sorry
