-- Prove2me | Theorems.hex_c4.hex_52.Thm_GlobalTheory_EvenLatIwasawa_exists_reflection
-- name    : GlobalTheory.EvenLatIwasawa.exists_reflection
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:31:57.073702+00:00
-- url     : https://prove2.me/theorems/c4523c2b-9d1c-487d-8bf2-5e5f1cacbbd6
-- title:
--   Even Lat Iwasawa: exists reflection
-- statement:
--   The Even Lat Iwasawa construction uses the exists reflection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L57-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L57-L81

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
variable {R : Subring A} {L : Submodule R (Fin n → A)}

theorem GlobalTheory.EvenLatIwasawa.exists_reflection (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (hR : ∀ a ∈ R, σ a ∈ R)
    (hL : ∀ u ∈ L, ∀ v ∈ L, hform σ J u v ∈ R) {u : Fin n → A} (hu : u ∈ L) {c : A} (hc : c ∈ R)
    (h : c + σ c + c * σ c * hform σ J u u = 0) :
    ∃ k ∈ UJ σ J ⊓ stabGL L, ∀ v, k.1 *ᵥ v = v + (c * hform σ J u v) • u := by sorry
