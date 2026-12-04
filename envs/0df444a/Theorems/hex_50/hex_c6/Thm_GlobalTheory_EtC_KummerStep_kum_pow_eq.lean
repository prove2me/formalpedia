-- Prove2me | Theorems.hex_50.hex_c6.Thm_GlobalTheory_EtC_KummerStep_kum_pow_eq
-- name    : GlobalTheory.EtC.KummerStep.kum_pow_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:59:45.958548+00:00
-- url     : https://prove2.me/theorems/50c6bd37-b9e0-59cf-ac72-e2de12261856
-- title:
--   Kummer Step: kum pow eq
-- statement:
--   The Kummer Step construction uses the kum pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKummerClassAgreeingNearZeros.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKummerClassAgreeingNearZeros.lean#L39-L43

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_b9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturalityStatement
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassKummerClassAdditiveStatement
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerClassOnFinerEtaleNbhdCurveStatement
import Definitions.hex_2e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLocalizationEtaleNbhdEqUnitMulPowStatement
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKummerClassAgreeingNearZeros
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerStep

theorem GlobalTheory.EtC.KummerStep.kum_pow_eq (q : ℕ) [NeZero q] {A : Type} [CommRing A] (hq : IsUnit (q : A)) (u v : Aˣ) :
    kum q (gU A (u * v ^ q)) = kum q (gU A u) := by sorry
