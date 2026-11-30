-- Prove2me | Theorems.hex_d2.hex_c9.Thm_GlobalTheory_EtC_TwMul_secMap_comp
-- name    : GlobalTheory.EtC.TwMul.secMap_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:40:01.037867+00:00
-- url     : https://prove2.me/theorems/d2c9d6d2-cba7-592f-b7c8-bff43c87d14c
-- title:
--   Tw Mul: sec Map comp
-- statement:
--   The Tw Mul construction uses the sec Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulIsTensorPairing.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistMulIsTensorPairing.lean#L17-L18

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairingStatement
import Definitions.hex_94.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalPropertyStatement
import Definitions.hex_ef.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroTensorOfDegreeZeroComplexesStatement
import Definitions.hex_13.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistGeneratorTmulOrderLocallyStatement
import Definitions.hex_9a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateTwistMulDegreeZeroHomStatement
import Definitions.hex_28.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallySurjectiveStatement
import Definitions.hex_bf.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallyInjectiveStatement
import Definitions.hex_8e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorOfCompatIsIsoTargetStatement
import Definitions.hex_77.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulIsTensorPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TwMul

theorem GlobalTheory.EtC.TwMul.secMap_comp {R : Type} [CommRing R] {F G H : Shv R} (f : F ⟶ G) (g : G ⟶ H) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (f ≫ g) x = Sec.map g (Sec.map f x) := by sorry
