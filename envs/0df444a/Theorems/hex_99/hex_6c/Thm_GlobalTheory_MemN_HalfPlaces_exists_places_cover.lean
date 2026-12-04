-- Prove2me | Theorems.hex_99.hex_6c.Thm_GlobalTheory_MemN_HalfPlaces_exists_places_cover
-- name    : GlobalTheory.MemN.HalfPlaces.exists_places_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:20.225146+00:00
-- url     : https://prove2.me/theorems/996c414b-4689-51fe-9f35-9f0b897c9371
-- title:
--   Half Places: exists places cover
-- statement:
--   The Half Places construction uses the exists places cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHalfPlacesTypePrime.lean#L48-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHalfPlacesTypePrime.lean#L48-L110

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_c8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHalfPlacesTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.HalfPlaces
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.Mem.GaloisStage
open scoped Pointwise
variable {R : Ranks}

theorem GlobalTheory.MemN.HalfPlaces.exists_places_cover (H : Host R) {p : ℕ} (hp : p.Prime)
    (hs : (placesOver H.E p).ncard = Module.finrank ℚ H.E) :
    ∃ e : Fin R.f → PlE H, (∀ i, e i ∈ placesOver H.E p) ∧ Function.Injective e ∧
      (∀ i j, ¬ IsConjPl H (e i) (e j)) ∧ ∀ w ∈ placesOver H.E p, ∃ v, w = e v ∨ IsConjPl H (e v) w := by sorry
