-- Prove2me | Theorems.hex_9c.hex_5e.Thm_PushoutAlternative_isPushout_alternative
-- name    : PushoutAlternative.isPushout_alternative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:51.104562+00:00
-- url     : https://prove2.me/theorems/9c5e8f0f-2907-567b-805f-154404730e78
-- title:
--   Pushout Alternative: is Pushout alternative
-- statement:
--   The Pushout Alternative construction uses the is Pushout alternative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/pushout_alternative.lean#L17-L34
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/pushout_alternative.lean#L17-L34

import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Definitions.hex_b9.hex_73.Def_Lean4_pushout_alternative
set_option autoImplicit true
universe u
open CategoryTheory
open PushoutAlternative
variable {X X₁ X₂ X₀ : Cat.{u, u}} {i₁: X₀ ⟶ X₁} {i₂ : X₀ ⟶ X₂} {j₁ : X₁ ⟶ X} {j₂: X₂ ⟶ X}

theorem PushoutAlternative.isPushout_alternative (h_comm : i₁ ≫ j₁ = i₂ ≫ j₂)
  (h_uniq : ∀ (C : Cat.{u, u}) (F₁ : X₁ ⟶ C) (F₂ : X₂ ⟶ C) (_ : i₁ ≫ F₁ = i₂ ≫ F₂),
      ∃! (F : X ⟶ C), j₁ ≫ F = F₁ ∧ j₂ ≫ F = F₂) :
    IsPushout i₁ i₂ j₁ j₂ := by sorry
