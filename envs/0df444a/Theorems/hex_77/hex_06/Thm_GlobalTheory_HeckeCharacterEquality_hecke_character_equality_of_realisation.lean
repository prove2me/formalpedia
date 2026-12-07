-- Prove2me | Theorems.hex_77.hex_06.Thm_GlobalTheory_HeckeCharacterEquality_hecke_character_equality_of_realisation
-- name    : GlobalTheory.HeckeCharacterEquality.hecke_character_equality_of_realisation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:26.055669+00:00
-- url     : https://prove2.me/theorems/77061b7f-2269-520e-a974-e0a635a92fad
-- title:
--   Hecke Character Equality: hecke character equality of realisation
-- statement:
--   The Hecke Character Equality construction uses the hecke character equality of realisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/HeckeCharacterEqualityOfRealisation.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/HeckeCharacterEqualityOfRealisation.lean#L18-L31

import Definitions.hex_2c.hex_75.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_HeckeCharacterEqualityOfRealisation
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_c3.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeCharacterEqualityOfRealisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.HeckeCharacterEquality
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition

theorem GlobalTheory.HeckeCharacterEquality.hecke_character_equality_of_realisation : _root_.UpperTheory.GalS.HeckeCharacterEqualityOfRealisationAlt := by sorry
