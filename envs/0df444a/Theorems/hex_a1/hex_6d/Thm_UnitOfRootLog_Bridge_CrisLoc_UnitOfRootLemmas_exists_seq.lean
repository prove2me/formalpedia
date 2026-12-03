-- Prove2me | Theorems.hex_a1.hex_6d.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_exists_seq
-- name    : UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas.exists_seq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:22:23.969669+00:00
-- url     : https://prove2.me/theorems/a16d69cc-7b3c-51f3-b678-5d582d168ae5
-- title:
--   Unit Of Root Lemmas: exists seq
-- statement:
--   The Unit Of Root Lemmas construction uses the exists seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L1217-L1242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L1217-L1242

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
open UnitOfRootLog
open Ideal Reformulated.AutPerF
open UnitOfRootLog.Bridge UnitOfRootLog.Bridge.CrisLoc UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

theorem UnitOfRootLog.Bridge.CrisLoc.UnitOfRootLemmas.exists_seq (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    ∃ y : ℕ → AcrisZero p R, ∀ n,
      (p : AcrisZero p R) ^ n * ((algebraMap (Ainf p R) (AcrisZero p R) u - 1) * y n) =
        algebraMap (Ainf p R) (AcrisZero p R) u ^ p ^ (n + 1) - 1 ∧
      (p : AcrisZero p R) ^ n ∣ y (n + 1) - y n := by sorry
