-- Prove2me | Theorems.hex_cb.hex_8d.Thm_Formalism_MainNotions_Pk_familyLevelPrimeInputs_of_sizes
-- name    : Formalism.MainNotions.Pk.familyLevelPrimeInputs_of_sizes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:06:45.015957+00:00
-- url     : https://prove2.me/theorems/cb8d1a9d-33b3-50f7-a1c9-90872329ae12
-- title:
--   Pk: family Level Prime Inputs of sizes
-- statement:
--   The Pk construction uses the family Level Prime Inputs of sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/FamilyLevelPrimeInputsOfSizes.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/FamilyLevelPrimeInputsOfSizes.lean#L49-L54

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

theorem Formalism.MainNotions.Pk.familyLevelPrimeInputs_of_sizes {crystallineComparison : ℝ} (he : 0 < eps) (hT : TuSize Fm) (hDl : J.DlSize Fm) (hS : DGamSmooth Fm) (h10 : LevelPrimeItems Fm crystallineComparison) (B : BrT Fm) :
    WeightDegreeSizes.FamilyLevelPrimeInputs Fm := by sorry
