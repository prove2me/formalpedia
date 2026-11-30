-- Prove2me | Theorems.hex_c3.hex_94.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_injectivity_family_of_theorem
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.injectivity_family_of_theorem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:57.852139+00:00
-- url     : https://prove2.me/theorems/c394fce4-bd7a-512e-861c-c219b79dd79a
-- title:
--   Joint Eigenvalue Bounds From Any Datum: injectivity family of theorem
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the injectivity family of theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L41-L42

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.injectivity_family_of_theorem (h : ThinScalesBound.OrbitValuationBound Fm) : JointEigenvalueBoundsFromAnyDatum.admF4 Fm := by sorry
