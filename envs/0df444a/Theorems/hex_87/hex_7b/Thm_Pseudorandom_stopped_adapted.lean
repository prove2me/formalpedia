-- Prove2me | Theorems.hex_87.hex_7b.Thm_Pseudorandom_stopped_adapted
-- name    : Pseudorandom.stopped_adapted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:48:18.344461+00:00
-- url     : https://prove2.me/theorems/877b7721-a4c1-4340-8f5b-5be04e7c8401
-- title:
--   Pseudorandom: stopped adapted
-- statement:
--   The Pseudorandom construction uses the stopped adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Vendor/Freedman.lean#L143-L151
-- source:
--   https://github.com/jtraverso/gjkkl-matching-count/blob/2d51367b7777a669de247e10b5e93229c8e06f1c/GJKKL/Vendor/Freedman.lean#L143-L151

module
public import Definitions.hex_ed.hex_ed.Def_RequestProject_Pseudorandom_Bernstein
public import Definitions.hex_80.hex_55.Def_GJKKL_Vendor_Freedman
set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {α : Type*} [Fintype α] {n : ℕ}
variable {P : Fin n → α → ℝ} {X : ℕ → (Fin n → α) → ℝ} {G : ℕ → (Fin n → α) → Prop}
omit [Fintype α]

theorem Pseudorandom.stopped_adapted (hX : ∀ k, Adapted k (X k)) (hG : ∀ k, Adapted k (G k)) :
    ∀ k, Adapted k (stopped X G k)
  := by sorry
