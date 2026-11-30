-- Prove2me | Theorems.hex_5f.hex_f4.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_first_hypothesis_of_lifting
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.first_hypothesis_of_lifting
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:49.411515+00:00
-- url     : https://prove2.me/theorems/5ff4950d-f5b4-4db5-9fff-4d95e2580d74
-- title:
--   Joint Eigenvalue Bounds From Any Datum: first hypothesis of lifting
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the first hypothesis of lifting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L6-L7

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.first_hypothesis_of_lifting (D : Formalism.BasicNotions.D7) (C : ℝ) (h : ThinScalesBound.aux₃ D C) : JointEigenvalueBoundsFromAnyDatum.adm1 D := by sorry
