-- Prove2me | Theorems.hex_74.hex_c7.Thm_LateralTheory_EtaleFoundations_pa_sec_map_comp
-- name    : LateralTheory.EtaleFoundations.pa_sec_map_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:05.639897+00:00
-- url     : https://prove2.me/theorems/74c702cd-876a-51c4-ac58-10a88179c386
-- title:
--   Etale Foundations: pa sec map comp
-- statement:
--   The Etale Foundations construction uses the pa sec map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaPrecompPf.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaPrecompPf.lean#L12-L13

import Definitions.hex_42.hex_c5.Def_Development_EtaleCohomology_TateTwists_TPairAssocPf
import Definitions.hex_ba.hex_ca.Def_Development_EtaleCohomology_TateTwists_TPaPrecompPf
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

theorem LateralTheory.EtaleFoundations.pa_sec_map_comp {R : Type} [CommRing R] {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}}
    (x : Sec F U) : Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := by sorry
