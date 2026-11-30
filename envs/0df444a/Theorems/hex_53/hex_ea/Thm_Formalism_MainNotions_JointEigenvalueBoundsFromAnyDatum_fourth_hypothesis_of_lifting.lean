-- Prove2me | Theorems.hex_53.hex_ea.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_fourth_hypothesis_of_lifting
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.fourth_hypothesis_of_lifting
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:54.159457+00:00
-- url     : https://prove2.me/theorems/53eab7f4-2e8c-5061-8f00-e47236690298
-- title:
--   Joint Eigenvalue Bounds From Any Datum: fourth hypothesis of lifting
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the fourth hypothesis of lifting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L15-L16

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.fourth_hypothesis_of_lifting (D : Formalism.BasicNotions.D7) (C : ℝ) (h : ThinScalesBound.aux₃ D C) : JointEigenvalueBoundsFromAnyDatum.ArchimedeanSignatureMatching D C := by sorry
