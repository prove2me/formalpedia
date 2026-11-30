-- Prove2me | Theorems.hex_bb.hex_f3.Thm_GlobalTheory_EtC_chosenInjectiveResolutionAugmentation_eq_iota_comp
-- name    : GlobalTheory.EtC.chosenInjectiveResolutionAugmentation_eq_iota_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:16.32775+00:00
-- url     : https://prove2.me/theorems/bbf31a62-4beb-5e35-8c6a-6d57ac924e3c
-- title:
--   Et C: chosen Injective Resolution Augmentation eq iota comp
-- statement:
--   The Et C construction uses the chosen Injective Resolution Augmentation eq iota comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafSectionsExact.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChosenInjectiveResolutionEtaleSheafSectionsExact.lean#L26-L29

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_62.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.chosenInjectiveResolutionAugmentation_eq_iota_comp (R : Type) [CommRing R] (F : Shv R) :
    resι R F = (injectiveResolution F).ι.f 0 ≫ ((injectiveResolution F).cochainComplexXIso 0 0 rfl).inv := by sorry
