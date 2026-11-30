-- Prove2me | Theorems.hex_4a.hex_f8.Thm_P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_integrable_of_continuous__c3c9a19335e4
-- name    : P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_integrable_of_continuous__c3c9a19335e4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:44.647256+00:00
-- url     : https://prove2.me/theorems/4af8909b-889e-4ca6-95dd-352497fefced
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker C PW integrable of continuous  c3c9a19335e4: P2 M Ground Theory Automorphic Arch Whittaker C PW integrable of continuous  c3c9a19335e4
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker C PW integrable of continuous  c3c9a19335e4 construction uses the P2 M Ground Theory Automorphic Arch Whittaker C PW integrable of continuous  c3c9a19335e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L39-L40

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial

theorem P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_integrable_of_continuous__c3c9a19335e4 {f : U2 → ℝ} (hf : Continuous f) : Integrable f μK := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittakerC».«PW».«integrable_of_continuous'» := P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_integrable_of_continuous__c3c9a19335e4
