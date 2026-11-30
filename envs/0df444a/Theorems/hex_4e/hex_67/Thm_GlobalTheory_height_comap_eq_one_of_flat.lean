-- Prove2me | Theorems.hex_4e.hex_67.Thm_GlobalTheory_height_comap_eq_one_of_flat
-- name    : GlobalTheory.height_comap_eq_one_of_flat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:27:23.391799+00:00
-- url     : https://prove2.me/theorems/4e67f217-2187-4eb6-b334-217afd5c6396
-- title:
--   Global Theory: height comap eq one of flat
-- statement:
--   The Global Theory construction uses the height comap eq one of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightComapFlatHeightOne.lean#L6-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightComapFlatHeightOne.lean#L6-L38

import Mathlib
import Definitions.hex_e6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightComapFlatHeightOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.height_comap_eq_one_of_flat :
    ∀ {A R : Type} [CommRing A] [IsDomain A] [CommRing R] (φ : A →+* R), φ.Flat →
      ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 → Q.comap φ ≠ ⊥ → (Q.comap φ).height = 1 := by sorry
