-- Prove2me | Theorems.hex_8b.hex_f7.Thm_UpperTheory_Gal_productCup_of_system_field0_of
-- name    : UpperTheory.Gal.productCup_of_system.field0_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:04:12.903454+00:00
-- url     : https://prove2.me/theorems/8bf7bc6a-2f24-5aaa-8d56-791dba9204a6
-- title:
--   product Cup of system: field0 of
-- statement:
--   The product Cup of system construction uses the field0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/TraceEqZeroOfBot.lean#L49-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/TraceEqZeroOfBot.lean#L49-L89

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogBasisAndVanishingAboveDimensionStatement
import Definitions.hex_01.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TraceEqZeroOfBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.field0_of :
    FieldLe → ValBasic → Field0 := by sorry
