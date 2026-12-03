-- Prove2me | Theorems.hex_8e.hex_63.Thm_P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c
-- name    : P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:22:25.982886+00:00
-- url     : https://prove2.me/theorems/8e63e356-a476-5140-93db-81b2d2789c4f
-- title:
--   P2 M Factor Power Eval Bridge Adic Maps factor Pow eval  22c7b3fad59c: P2 M Factor Power Eval Bridge Adic Maps factor Pow eval  22c7b3fad59c
-- statement:
--   The P2 M Factor Power Eval Bridge Adic Maps factor Pow eval  22c7b3fad59c construction uses the P2 M Factor Power Eval Bridge Adic Maps factor Pow eval  22c7b3fad59c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L952-L958
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L952-L958

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_1a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Envelope
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FactorPowerEval

theorem P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c : ∀ {R : Type} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n) (x : AdicCompletion I R), Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by sorry

alias «FactorPowerEval».«Bridge».«AdicMaps».«factorPow_evalₐ» := P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c
