-- Prove2me | Theorems.hex_9d.hex_d9.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_assoc_log
-- name    : CrisAway.Bridge.CrisLoc.CrisAwayLemmas.exists_assoc_log
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:28:04.957267+00:00
-- url     : https://prove2.me/theorems/9dd94ce0-d6e4-47c5-9c0e-f911d679756c
-- title:
--   Cris Away Lemmas: exists assoc log
-- statement:
--   The Cris Away Lemmas construction uses the exists assoc log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L401-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrystallineLogarithm/ExistsPowDivFactorial.lean#L401-L451

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisAway
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisAway.Bridge CrisAway.Bridge.CrisLoc CrisAway.Bridge.CrisLoc.CrisAwayLemmas
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable [IsDomain R] [CharZero R]
omit [IsDomain R] [CharZero R]

theorem CrisAway.Bridge.CrisLoc.CrisAwayLemmas.exists_assoc_log (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    ∃ l : Acris p R, (p : Acris p R) ^ 2 * l = algebraMap (Ainf p R) _ u ^ p ^ 2 - 1 ∧
      Associated l (Acris.log u hu) := by sorry
