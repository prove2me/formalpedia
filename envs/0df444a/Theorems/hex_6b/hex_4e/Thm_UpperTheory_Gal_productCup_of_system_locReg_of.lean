-- Prove2me | Theorems.hex_6b.hex_4e.Thm_UpperTheory_Gal_productCup_of_system_locReg_of
-- name    : UpperTheory.Gal.productCup_of_system.locReg_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:08:23.765222+00:00
-- url     : https://prove2.me/theorems/6b4eb89d-7905-5439-986a-40ebf63b8956
-- title:
--   product Cup of system: loc Reg of
-- statement:
--   The product Cup of system construction uses the loc Reg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLocReg.lean#L216-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLocReg.lean#L216-L287

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureProjectiveOverStandardOpenRingStatement
import Definitions.hex_0b.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLocReg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open RingTheory.Sequence
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.locReg_of :
    LocForms → DtBasic → ValBasic → LocReg := by sorry
