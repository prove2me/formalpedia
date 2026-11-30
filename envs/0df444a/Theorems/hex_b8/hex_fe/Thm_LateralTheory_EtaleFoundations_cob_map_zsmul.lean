-- Prove2me | Theorems.hex_b8.hex_fe.Thm_LateralTheory_EtaleFoundations_cob_map_zsmul
-- name    : LateralTheory.EtaleFoundations.cob_map_zsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:38.9303+00:00
-- url     : https://prove2.me/theorems/b8feab70-98af-59a1-9c89-f3415cb90d53
-- title:
--   Etale Foundations: cob map zsmul
-- statement:
--   The Etale Foundations construction uses the cob map zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou.lean#L21-L23

import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_b4.hex_4a.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialSchemeCocycleVanishingAtIdIsCobou
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.cob_map_zsmul {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (c : ℤ) (z : Sec F U) :
    Sec.map φ (c • z) = c • Sec.map φ z := by sorry
