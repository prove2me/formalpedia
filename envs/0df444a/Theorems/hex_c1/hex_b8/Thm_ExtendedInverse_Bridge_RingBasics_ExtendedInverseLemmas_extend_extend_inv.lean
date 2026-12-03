-- Prove2me | Theorems.hex_c1.hex_b8.Thm_ExtendedInverse_Bridge_RingBasics_ExtendedInverseLemmas_extend_extend_inv
-- name    : ExtendedInverse.Bridge.RingBasics.ExtendedInverseLemmas.extend_extend_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:22:25.227555+00:00
-- url     : https://prove2.me/theorems/c1b89900-3154-5c50-a8c9-0fdbf7db6b4a
-- title:
--   Extended Inverse Lemmas: extend extend inv
-- statement:
--   The Extended Inverse Lemmas construction uses the extend extend inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L1059-L1070
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/MemAcris0OfFactorialMul.lean#L1059-L1070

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
open ExtendedInverse
open ExtendedInverse.Bridge ExtendedInverse.Bridge.RingBasics ExtendedInverse.Bridge.RingBasics.ExtendedInverseLemmas
open Reformulated.AutPerF

theorem ExtendedInverse.Bridge.RingBasics.ExtendedInverseLemmas.extend_extend_inv {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Fact ¬IsUnit (p : R)] {G : Type*} [Group G] [MulSemiringAction G R] (g : G)
    (x : AinfInv p R) :
    AinfInv.extend p (Ainf.map p (MulSemiringAction.toRingHom G R g))
      (AinfInv.extend p (Ainf.map p (MulSemiringAction.toRingHom G R g⁻¹)) x) = x := by sorry
