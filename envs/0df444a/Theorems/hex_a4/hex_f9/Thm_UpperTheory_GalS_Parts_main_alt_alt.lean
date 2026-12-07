-- Prove2me | Theorems.hex_a4.hex_f9.Thm_UpperTheory_GalS_Parts_main_alt_alt
-- name    : UpperTheory.GalS.Parts.main_alt_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:45:52.410735+00:00
-- url     : https://prove2.me/theorems/a4f93d81-efc0-5df5-926a-3aba36695ea7
-- title:
--   Parts: main alt alt
-- statement:
--   The Parts construction uses the main alt alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SParts.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SParts.lean#L15-L16

import Definitions.hex_0a.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_ConstituentConditionAtDistinguishedPrime
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartsGive
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_04.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Conclusion42OfParts
import Definitions.hex_0c.hex_60.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Parts
open UpperTheory.GalS GlobalTheory.NRows GlobalTheory.AbsIrrConstituents Pointwise

theorem UpperTheory.GalS.Parts.main_alt_alt : ∀ D : D7, _root_.GlobalTheory.NRows.SummandsSuffice D := by sorry
