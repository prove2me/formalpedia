-- Prove2me | Theorems.hex_d2.hex_91.Thm_Formalism_MainNotions_JointEvBounds_ownEv_of_all
-- name    : Formalism.MainNotions.JointEvBounds.ownEv_of_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:37:40.993526+00:00
-- url     : https://prove2.me/theorems/d2914264-0dca-4c94-b9d3-40a9df82490b
-- title:
--   Joint Ev Bounds: own Ev of all
-- statement:
--   The Joint Ev Bounds construction uses the own Ev of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L28-L30

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.JointEvBounds.ownEv_of_all {P : ∀ x, Fm.Ix x → Prop} (h : ∀ x i, P x i) :
    S.OwnEv Fm fun _ _ x i => P x i := by sorry
