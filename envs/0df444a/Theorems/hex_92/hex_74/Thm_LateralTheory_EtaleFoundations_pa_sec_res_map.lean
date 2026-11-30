-- Prove2me | Theorems.hex_92.hex_74.Thm_LateralTheory_EtaleFoundations_pa_sec_res_map
-- name    : LateralTheory.EtaleFoundations.pa_sec_res_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:04.988931+00:00
-- url     : https://prove2.me/theorems/9274be22-54db-58e0-b186-35bb0ea3a1dd
-- title:
--   Etale Foundations: pa sec res map
-- statement:
--   The Etale Foundations construction uses the pa sec res map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaPrecompPf.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPaPrecompPf.lean#L7-L10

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

theorem LateralTheory.EtaleFoundations.pa_sec_res_map {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U)
    (x : Sec F U) : Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) := by sorry
