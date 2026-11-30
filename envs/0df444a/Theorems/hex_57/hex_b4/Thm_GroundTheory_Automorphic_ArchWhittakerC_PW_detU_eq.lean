-- Prove2me | Theorems.hex_57.hex_b4.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_detU_eq
-- name    : GroundTheory.Automorphic.ArchWhittakerC.PW.detU_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:42:55.603418+00:00
-- url     : https://prove2.me/theorems/57b40a78-6cb1-516a-a451-3a6f41397d5b
-- title:
--   PW: det U eq
-- statement:
--   The PW construction uses the det U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/PeterWeyl.lean#L23-L24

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

theorem GroundTheory.Automorphic.ArchWhittakerC.PW.detU_eq (k : U2) : detU k = ent 0 0 k * ent 1 1 k - ent 0 1 k * ent 1 0 k := by sorry
