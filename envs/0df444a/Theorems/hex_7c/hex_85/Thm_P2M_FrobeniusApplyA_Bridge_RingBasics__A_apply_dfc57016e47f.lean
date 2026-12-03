-- Prove2me | Theorems.hex_7c.hex_85.Thm_P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f
-- name    : P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:22:23.044078+00:00
-- url     : https://prove2.me/theorems/7c85240c-5498-5e6f-9889-66f0c57ba8f1
-- title:
--   P2 M Frobenius Apply A Bridge Ring Basics  A apply dfc57016e47f: P2 M Frobenius Apply A Bridge Ring Basics  A apply dfc57016e47f
-- statement:
--   The P2 M Frobenius Apply A Bridge Ring Basics  A apply dfc57016e47f construction uses the P2 M Frobenius Apply A Bridge Ring Basics  A apply dfc57016e47f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L678-L680
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L678-L680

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
open FrobeniusApplyA

theorem P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f : ∀ (l : ℕ) [Fact l.Prime] (x : (Reformulated.AutPerF.Ainf l ↥(PadicComplexInt l))), (Reformulated.AutPerF.Ainf.frob l ↥(PadicComplexInt l)) x = WittVector.frobenius x := by sorry

alias «FrobeniusApplyA».«Bridge».«RingBasics».«φA_apply» := P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f
