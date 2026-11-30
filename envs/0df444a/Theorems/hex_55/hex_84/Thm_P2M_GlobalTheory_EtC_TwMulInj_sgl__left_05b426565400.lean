-- Prove2me | Theorems.hex_55.hex_84.Thm_P2M_GlobalTheory_EtC_TwMulInj_sgl__left_05b426565400
-- name    : P2M_GlobalTheory_EtC_TwMulInj_sgl__left_05b426565400
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:28.643748+00:00
-- url     : https://prove2.me/theorems/558494f8-1006-5d07-9fa0-042bf154cd29
-- title:
--   P2 M Global Theory Et C Tw Mul Inj sgl  left 05b426565400: P2 M Global Theory Et C Tw Mul Inj sgl  left 05b426565400
-- statement:
--   The P2 M Global Theory Et C Tw Mul Inj sgl  left 05b426565400 construction uses the P2 M Global Theory Et C Tw Mul Inj sgl  left 05b426565400 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulDegreeZeroLocallyInjective.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulDegreeZeroLocallyInjective.lean#L33-L36

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_d7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallyInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TwMulInj

theorem P2M_GlobalTheory_EtC_TwMulInj_sgl__left_05b426565400 {R : Type} [CommRing R] (F : Shv R) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).hom (Sec.map (sglι F) x) = x := by sorry

alias «GlobalTheory».«EtC».«TwMulInj».«sglι_left» := P2M_GlobalTheory_EtC_TwMulInj_sgl__left_05b426565400
