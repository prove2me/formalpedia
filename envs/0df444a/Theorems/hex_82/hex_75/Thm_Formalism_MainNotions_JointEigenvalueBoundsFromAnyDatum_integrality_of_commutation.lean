-- Prove2me | Theorems.hex_82.hex_75.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_integrality_of_commutation
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.integrality_of_commutation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:00:35.586953+00:00
-- url     : https://prove2.me/theorems/8275310b-40d0-4c39-aaab-544b336ca6ad
-- title:
--   Joint Eigenvalue Bounds From Any Datum: integrality of commutation
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the integrality of commutation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L12-L13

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.integrality_of_commutation (D : Formalism.BasicNotions.D7) (C : ℝ) (h : ThinScalesBound.aux₃ D C) : JointEigenvalueBoundsFromAnyDatum.adm3 D := by sorry
