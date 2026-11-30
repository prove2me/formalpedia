-- Prove2me | Theorems.hex_a8.hex_a9.Thm_Formalism_MainNotions_J_family_theta_term_of_integrality
-- name    : Formalism.MainNotions.J.family_theta_term_of_integrality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:19.257835+00:00
-- url     : https://prove2.me/theorems/a8a93a0d-f81c-5a86-9235-ddb9216e39c8
-- title:
--   J: family theta term of integrality
-- statement:
--   The J construction uses the family theta term of integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L76-L84

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.family_theta_term_of_integrality {eps : ℝ} (Fm : FamP eps) (C : ℝ) (hT : TuSize Fm) (hDl : DlSize Fm)
    (hfree : ∀ x (i : Fm.Ix x), Formalism.MainNotions.GlobalTheoryTheory.ThFree (Fm.D x i))
    (h22 : ∀ x (i : Fm.Ix x), Formalism.MainNotions.GlobalTheoryTheory.ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C) : Formalism.MainNotions.placeRankTwoOne.ThetaNormFamily Fm := by sorry
