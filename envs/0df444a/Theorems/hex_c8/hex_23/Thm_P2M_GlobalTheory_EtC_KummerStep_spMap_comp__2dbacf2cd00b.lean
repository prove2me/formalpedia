-- Prove2me | Theorems.hex_c8.hex_23.Thm_P2M_GlobalTheory_EtC_KummerStep_spMap_comp__2dbacf2cd00b
-- name    : P2M_GlobalTheory_EtC_KummerStep_spMap_comp__2dbacf2cd00b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:56.958577+00:00
-- url     : https://prove2.me/theorems/c8237aaf-b02b-5972-9e17-9249d0abe8d7
-- title:
--   P2 M Global Theory Et C Kummer Step sp Map comp  2dbacf2cd00b: P2 M Global Theory Et C Kummer Step sp Map comp  2dbacf2cd00b
-- statement:
--   The P2 M Global Theory Et C Kummer Step sp Map comp  2dbacf2cd00b construction uses the P2 M Global Theory Et C Kummer Step sp Map comp  2dbacf2cd00b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKummerClassAgreeingNearZeros.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKummerClassAgreeingNearZeros.lean#L15-L17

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

theorem P2M_GlobalTheory_EtC_KummerStep_spMap_comp__2dbacf2cd00b {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry

alias «GlobalTheory».«EtC».«KummerStep».«spMap_comp'» := P2M_GlobalTheory_EtC_KummerStep_spMap_comp__2dbacf2cd00b
