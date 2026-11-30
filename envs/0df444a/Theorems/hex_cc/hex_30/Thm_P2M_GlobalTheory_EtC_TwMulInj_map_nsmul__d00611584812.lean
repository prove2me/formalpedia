-- Prove2me | Theorems.hex_cc.hex_30.Thm_P2M_GlobalTheory_EtC_TwMulInj_map_nsmul__d00611584812
-- name    : P2M_GlobalTheory_EtC_TwMulInj_map_nsmul__d00611584812
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:27.799442+00:00
-- url     : https://prove2.me/theorems/cc30d8c9-c5dc-5dbd-b218-9c1c39de6167
-- title:
--   P2 M Global Theory Et C Tw Mul Inj map nsmul  d00611584812: P2 M Global Theory Et C Tw Mul Inj map nsmul  d00611584812
-- statement:
--   The P2 M Global Theory Et C Tw Mul Inj map nsmul  d00611584812 construction uses the P2 M Global Theory Et C Tw Mul Inj map nsmul  d00611584812 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulDegreeZeroLocallyInjective.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulDegreeZeroLocallyInjective.lean#L54-L56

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

theorem P2M_GlobalTheory_EtC_TwMulInj_map_nsmul__d00611584812 {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (c : ℕ) (x : Sec F U) :
    Sec.map φ (c • x) = c • Sec.map φ x := by sorry

alias «GlobalTheory».«EtC».«TwMulInj».«map_nsmul'» := P2M_GlobalTheory_EtC_TwMulInj_map_nsmul__d00611584812
