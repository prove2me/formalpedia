-- Prove2me | Theorems.hex_72.hex_42.Thm_P2M_GlobalTheory_EtC_ResBasic_mono___f_zero_52bf90f89e8d
-- name    : P2M_GlobalTheory_EtC_ResBasic_mono___f_zero_52bf90f89e8d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:00.543796+00:00
-- url     : https://prove2.me/theorems/72423bb8-3f10-43b4-83d4-31e32b871159
-- title:
--   P2 M Global Theory Et C Res Basic mono   f zero 52bf90f89e8d: P2 M Global Theory Et C Res Basic mono   f zero 52bf90f89e8d
-- statement:
--   The P2 M Global Theory Et C Res Basic mono   f zero 52bf90f89e8d construction uses the P2 M Global Theory Et C Res Basic mono   f zero 52bf90f89e8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafProperties.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafProperties.lean#L17-L18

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

theorem P2M_GlobalTheory_EtC_ResBasic_mono___f_zero_52bf90f89e8d (F : Shv R) : Mono ((injectiveResolution F).ι.f 0) := by sorry

alias «GlobalTheory».«EtC».«ResBasic».«mono_ι_f_zero» := P2M_GlobalTheory_EtC_ResBasic_mono___f_zero_52bf90f89e8d
