-- Prove2me | Theorems.hex_bb.hex_e2.Thm_P2M_AdicEvaluationMap_Bridge_AdicMaps_eval__adicMap_4bf3ad6d8c57
-- name    : P2M_AdicEvaluationMap_Bridge_AdicMaps_eval__adicMap_4bf3ad6d8c57
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:22:25.09409+00:00
-- url     : https://prove2.me/theorems/bbe209cf-9476-544b-8417-49c6ebd7b5d7
-- title:
--   P2 M Adic Evaluation Map Bridge Adic Maps eval  adic Map 4bf3ad6d8c57: P2 M Adic Evaluation Map Bridge Adic Maps eval  adic Map 4bf3ad6d8c57
-- statement:
--   The P2 M Adic Evaluation Map Bridge Adic Maps eval  adic Map 4bf3ad6d8c57 construction uses the P2 M Adic Evaluation Map Bridge Adic Maps eval  adic Map 4bf3ad6d8c57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L864-L865
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L864-L865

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
open AdicEvaluationMap

theorem P2M_AdicEvaluationMap_Bridge_AdicMaps_eval__adicMap_4bf3ad6d8c57 : ∀ {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) (n : ℕ) (x : AdicCompletion I R), AdicCompletion.evalₐ J n (Reformulated.AutPerF.adicMap I J f hf x) = (Ideal.quotientMap (J ^ n) f (Reformulated.AutPerF.pow_le_comap_pow hf n)) (AdicCompletion.evalₐ I n x) := by sorry

alias «AdicEvaluationMap».«Bridge».«AdicMaps».«evalₐ_adicMap» := P2M_AdicEvaluationMap_Bridge_AdicMaps_eval__adicMap_4bf3ad6d8c57
