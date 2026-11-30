-- Prove2me | Theorems.hex_48.hex_c5.Thm_GlobalTheory_EtC_smooth_surjective_loc_sections
-- name    : GlobalTheory.EtC.smooth_surjective_loc_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:25:59.251812+00:00
-- url     : https://prove2.me/theorems/48c56bd1-ce01-58ef-aed7-b6561f343b4e
-- title:
--   Et C: smooth surjective loc sections
-- statement:
--   The Et C construction uses the smooth surjective loc sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothSurjectiveEtaleLocallyHasSections.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothSurjectiveEtaleLocallyHasSections.lean#L10-L27

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCover
import Definitions.hex_3d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleQuasiSectionOfSmoothSchemeHomStatement
import Definitions.hex_73.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveEtaleLocallyHasSections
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

theorem GlobalTheory.EtC.smooth_surjective_loc_sections : ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [Smooth f] [Surjective f] (U : Scheme.{0}) (y : U ⟶ X), Loc U fun V g => ∃ x : V ⟶ Y, x ≫ f = g ≫ y := by sorry
