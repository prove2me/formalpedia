-- Prove2me | Theorems.hex_b0.hex_fc.Thm_UpperTheory_Gal_Mod_spSpecIf
-- name    : UpperTheory.Gal.Mod.spSpecIf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:40:05.653194+00:00
-- url     : https://prove2.me/theorems/b0fcddda-269d-5c4b-bc1f-3b0ad7efa4d7
-- title:
--   Mod: sp Spec If
-- statement:
--   The Mod construction uses the sp Spec If property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PSpSpecIf.lean#L18-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PSpSpecIf.lean#L18-L107

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_77.hex_9d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SpecGood
import Definitions.hex_a3.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpValsub
import Definitions.hex_7d.hex_d5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_GenericFibreEqvOfSmoothOfNormalLocalDomain
import Definitions.hex_7c.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_SpecializationEqvOfProperOfStrictlyHenselian
import Definitions.hex_67.hex_00.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpUnit
import Definitions.hex_0b.hex_43.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpHqBij
import Definitions.hex_7f.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpPbEqv
import Definitions.hex_cc.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpPaste
import Definitions.hex_e7.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpSpecIf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et GlobalTheory.EtC

theorem UpperTheory.Gal.Mod.spSpecIf :
    GlobalTheory.EtC.E2 → GlobalTheory.EtC.E3 → GlobalTheory.EtC.SpecGood := by sorry
