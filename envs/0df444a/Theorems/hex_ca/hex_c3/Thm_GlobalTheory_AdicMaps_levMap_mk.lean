-- Prove2me | Theorems.hex_ca.hex_c3.Thm_GlobalTheory_AdicMaps_levMap_mk
-- name    : GlobalTheory.AdicMaps.levMap_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:33:30.936385+00:00
-- url     : https://prove2.me/theorems/cac3722e-2450-5364-b708-6ec1d5b1ea30
-- title:
--   Adic Maps: lev Map mk
-- statement:
--   The Adic Maps construction uses the lev Map mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/AdicMaps.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/AdicMaps.lean#L24-L26

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_64.hex_47.Thm_AdicLevelMap_Bridge_AdicMaps_levMap_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Formalism.Per
open GlobalTheory GlobalTheory.AdicMaps
open Formalism
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.AdicMaps.levMap_mk (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) (n : ℕ) (r : R) :
    levMap I J f hf n (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (f r) := by sorry
