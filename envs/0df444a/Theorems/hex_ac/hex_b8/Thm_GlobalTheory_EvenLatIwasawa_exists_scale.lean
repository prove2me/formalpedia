-- Prove2me | Theorems.hex_ac.hex_b8.Thm_GlobalTheory_EvenLatIwasawa_exists_scale
-- name    : GlobalTheory.EvenLatIwasawa.exists_scale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:06.516484+00:00
-- url     : https://prove2.me/theorems/acb8157c-0d30-4242-8640-eac2b34c78df
-- title:
--   Even Lat Iwasawa: exists scale
-- statement:
--   The Even Lat Iwasawa construction uses the exists scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L186-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L186-L207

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

theorem GlobalTheory.EvenLatIwasawa.exists_scale (hσ : ∀ a, σ (σ a) = a)
    (hB : ∀ a b : A, ∃ u ∈ R, ∃ v ∈ R, ∃ r ∈ R, ∃ r' ∈ R, a = r * (u * a + v * b) ∧ b = r' * (u * a + v * b))
    (hfg : L.FG) (hfull : ∀ v, ∃ c : Aˣ, c.1 • v ∈ L)
    (hmax : ∀ x, hform σ J x x = 0 → (∀ v ∈ L, hform σ J x v ∈ R) → x ∈ L)
    {x y : Fin n → A} (hxx : hform σ J x x = 0) (hxy : hform σ J x y = 1) :
    ∃ s : Aˣ, s.1 • x ∈ L ∧ ∃ y ∈ L, hform σ J (s.1 • x) y = 1 := by sorry
