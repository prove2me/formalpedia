-- Prove2me | Theorems.hex_bb.hex_f2.Thm_P2M_GlobalTheory_EtC_ResBasic_sgl__comp_single_map_6660e8862de3
-- name    : P2M_GlobalTheory_EtC_ResBasic_sgl__comp_single_map_6660e8862de3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:54.591002+00:00
-- url     : https://prove2.me/theorems/bbf24db3-b89d-5d0c-a02f-76a1b600b7db
-- title:
--   P2 M Global Theory Et C Res Basic sgl  comp single map 6660e8862de3: P2 M Global Theory Et C Res Basic sgl  comp single map 6660e8862de3
-- statement:
--   The P2 M Global Theory Et C Res Basic sgl  comp single map 6660e8862de3 construction uses the P2 M Global Theory Et C Res Basic sgl  comp single map 6660e8862de3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafProperties.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafProperties.lean#L26-L32

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.ResBasic
variable (R : Type) [CommRing R]

theorem P2M_GlobalTheory_EtC_ResBasic_sgl__comp_single_map_6660e8862de3 {F G : Shv R} (φ : F ⟶ G) :
    sglι F ≫ ((CochainComplex.singleFunctor (Shv R) 0).map φ).f 0 = φ ≫ sglι G := by sorry

alias «GlobalTheory».«EtC».«ResBasic».«sglι_comp_single_map» := P2M_GlobalTheory_EtC_ResBasic_sgl__comp_single_map_6660e8862de3
