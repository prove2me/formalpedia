-- Prove2me | Theorems.hex_82.hex_b7.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_family_ev_bound_of_source
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.family_ev_bound_of_source
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:53.569852+00:00
-- url     : https://prove2.me/theorems/82b7e737-b769-5802-b57e-94c7d10dd099
-- title:
--   Joint Eigenvalue Bounds From Any Datum: family ev bound of source
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the family ev bound of source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L44-L45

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.family_ev_bound_of_source (h : ThinScalesBound.OrbitValuationBound Fm) : JointEigenvalueBoundsFromAnyDatum.admF5 Fm := by sorry
