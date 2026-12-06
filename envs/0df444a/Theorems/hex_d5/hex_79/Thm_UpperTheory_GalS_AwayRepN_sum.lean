-- Prove2me | Theorems.hex_d5.hex_79.Thm_UpperTheory_GalS_AwayRepN_sum
-- name    : UpperTheory.GalS.AwayRepN.sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:02:27.60248+00:00
-- url     : https://prove2.me/theorems/d5792090-2935-5249-8bcb-458b4f41524b
-- title:
--   Away Rep N: sum
-- statement:
--   The Away Rep N construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AlAwayRepsum.lean#L3-L3
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AlAwayRepsum.lean#L3-L3

import Definitions.hex_1b.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_EtaPiece
import Definitions.hex_36.hex_38.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AlAwayRepsum
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ed.hex_94.Thm_GlobalTheory_BCGal_AwayRep_sum
import Theorems.hex_b2.hex_c7.Thm_GlobalTheory_BCGal_liftSetupOverExtendedData_classSum_eq
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum
import Theorems.hex_db.hex_4f.Thm_UpperTheory_GalN_RelA_sum
import Theorems.hex_74.hex_24.Thm_UpperTheory_GalN_RelW_sum
import Theorems.hex_7c.hex_6b.Thm_UpperTheory_GalS_RelW_sum
import Theorems.hex_07.hex_94.Thm_UpperTheory_Lit_Car_RelA_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.GalS.AwayRepN.sum : type_of% (@GlobalTheory.BCGal.liftSetupOverExtendedData_classSum_eq) := by sorry
