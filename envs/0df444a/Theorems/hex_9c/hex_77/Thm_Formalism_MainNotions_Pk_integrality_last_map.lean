-- Prove2me | Theorems.hex_9c.hex_77.Thm_Formalism_MainNotions_Pk_integrality_last_map
-- name    : Formalism.MainNotions.Pk.integrality_last_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:06:44.659161+00:00
-- url     : https://prove2.me/theorems/9c77d956-b2ff-5a2e-91c1-4d9f715f56d9
-- title:
--   Pk: integrality last map
-- statement:
--   The Pk construction uses the integrality last map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/FamilyLevelPrimeInputsOfSizes.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/FamilyLevelPrimeInputsOfSizes.lean#L56-L58

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}

theorem Formalism.MainNotions.Pk.integrality_last_map {crystallineComparison : ℝ} (hT : TuSize Fm) (hDl : J.DlSize Fm) (h10 : LevelPrimeItems Fm crystallineComparison) :
    DIV.Ev Fm fun x _ i => WeightDegreeSizes.MemberChainIntegral (Fm.D x i) := by sorry
