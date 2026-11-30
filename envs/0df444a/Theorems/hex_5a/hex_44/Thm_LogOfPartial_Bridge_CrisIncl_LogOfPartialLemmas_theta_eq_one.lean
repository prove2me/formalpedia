-- Prove2me | Theorems.hex_5a.hex_44.Thm_LogOfPartial_Bridge_CrisIncl_LogOfPartialLemmas_theta_eq_one
-- name    : LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas.theta_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:17:22.837049+00:00
-- url     : https://prove2.me/theorems/5a441e81-214c-4574-93cf-0972e20cc64d
-- title:
--   Log Of Partial Lemmas: theta eq one
-- statement:
--   The Log Of Partial Lemmas construction uses the theta eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/FactorialMulTruncLog.lean#L133-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/FactorialMulTruncLog.lean#L133-L135

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LogOfPartial
open LogOfPartial.Bridge LogOfPartial.Bridge.CrisIncl LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas
open Reformulated.AutPerF
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

theorem LogOfPartial.Bridge.CrisIncl.LogOfPartialLemmas.theta_eq_one (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    BdRPlus.theta p R (algebraMap (Ainf p R) (BdRPlus p R) u) = 1 := by sorry
