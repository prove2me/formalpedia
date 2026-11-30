-- Prove2me | Theorems.hex_d8.hex_2e.Thm_GlobalTheory_EtC_ConeClass_mk_injective_sgl
-- name    : GlobalTheory.EtC.ConeClass.mk_injective_sgl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:38:32.997624+00:00
-- url     : https://prove2.me/theorems/d82e2701-6556-5ac2-bbe2-13b02536c5f2
-- title:
--   Cone Class: mk injective sgl
-- statement:
--   The Cone Class construction uses the mk injective sgl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeShortExactAugmentationClassEq.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MappingConeShortExactAugmentationClassEq.lean#L17-L29

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_cc.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfQuasiIsoStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_90.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeShortExactAugmentationClassEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ConeClass
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.ConeClass.mk_injective_sgl (X : Shv R) (I : Cx R) [I.IsStrictlyGE 0] :
    Function.Injective (CohomologyClass.mk : Cocycle (sgl X) I 0 → CohomologyClass (sgl X) I 0) := by sorry
