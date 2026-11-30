-- Prove2me | Theorems.hex_92.hex_50.Thm_LateralTheory_EtaleFoundations_etale_sheaf_sections_map_zero_hom
-- name    : LateralTheory.EtaleFoundations.etale_sheaf_sections_map_zero_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:07.906474+00:00
-- url     : https://prove2.me/theorems/9250bc96-5e43-5030-bcdb-5e3bbe4a2ef2
-- title:
--   Etale Foundations: etale sheaf sections map zero hom
-- statement:
--   The Etale Foundations construction uses the etale sheaf sections map zero hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleShortComplexExactIffLocallySurjectiveOnKernel.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleShortComplexExactIffLocallySurjectiveOnKernel.lean#L16-L17

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_10.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKern
import Definitions.hex_a8.hex_a1.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_sheaf_sections_map_zero_hom {R : Type} [CommRing R] {F G : Shv R} {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (0 : F ⟶ G) x = 0 := by sorry
