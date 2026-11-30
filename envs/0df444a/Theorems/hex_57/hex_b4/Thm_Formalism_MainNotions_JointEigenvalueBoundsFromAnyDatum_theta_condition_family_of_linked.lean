-- Prove2me | Theorems.hex_57.hex_b4.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_theta_condition_family_of_linked
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.theta_condition_family_of_linked
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:54.670419+00:00
-- url     : https://prove2.me/theorems/57b43db9-b41f-5fa5-be9a-906f3e7e2ea9
-- title:
--   Joint Eigenvalue Bounds From Any Datum: theta condition family of linked
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the theta condition family of linked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L35-L36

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.theta_condition_family_of_linked (h : ThinScalesBound.OrbitValuationBound Fm) : JointEigenvalueBoundsFromAnyDatum.admF2 Fm := by sorry
