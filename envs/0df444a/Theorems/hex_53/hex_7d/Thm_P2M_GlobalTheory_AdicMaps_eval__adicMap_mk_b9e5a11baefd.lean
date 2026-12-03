-- Prove2me | Theorems.hex_53.hex_7d.Thm_P2M_GlobalTheory_AdicMaps_eval__adicMap_mk_b9e5a11baefd
-- name    : P2M_GlobalTheory_AdicMaps_eval__adicMap_mk_b9e5a11baefd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:34:47.76967+00:00
-- url     : https://prove2.me/theorems/537d6a12-bdc8-53f0-9f0b-70147ccc5625
-- title:
--   P2 M Global Theory Adic Maps eval  adic Map mk b9e5a11baefd: P2 M Global Theory Adic Maps eval  adic Map mk b9e5a11baefd
-- statement:
--   The P2 M Global Theory Adic Maps eval  adic Map mk b9e5a11baefd construction uses the P2 M Global Theory Adic Maps eval  adic Map mk b9e5a11baefd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/AdicMaps.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/AdicMaps.lean#L48-L51

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_f5.hex_14.Thm_P2M_AdicEvaluationMk_Bridge_AdicMaps_eval__adicMap_mk_544d0293b4a8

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

theorem P2M_GlobalTheory_AdicMaps_eval__adicMap_mk_b9e5a11baefd (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) (n : ℕ)
    (x : AdicCompletion I R) (r : R) (h : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ r) :
    AdicCompletion.evalₐ J n (adicMap I J f hf x) = Ideal.Quotient.mk _ (f r) := by sorry

alias «GlobalTheory».«AdicMaps».«evalₐ_adicMap_mk» := P2M_GlobalTheory_AdicMaps_eval__adicMap_mk_b9e5a11baefd
