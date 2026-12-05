-- Prove2me | Theorems.hex_56.hex_60.Thm_WeilConjectures_Homological_natTransCommShift_of_whiskerLeft_localization
-- name    : WeilConjectures.Homological.natTransCommShift_of_whiskerLeft_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:33.141436+00:00
-- url     : https://prove2.me/theorems/5660d582-0569-5ce7-a738-42ae79145c37
-- title:
--   Commutation with shifts descends along a localization
-- statement:
--   Let $L:\mathcal C\to\mathcal D$ be a localization (at $W$) commuting with shifts and $\tau:G_1\to G_2$ a natural transformation between functors $\mathcal D\to\mathcal E$ commuting with shifts. If $\tau\circ L$ commutes with shifts, then so does $\tau$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5.1), p. 22 ($\Delta$-functors out of a derived category are determined by their composite with the localization). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory

theorem WeilConjectures.Homological.natTransCommShift_of_whiskerLeft_localization {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [L.CommShift ℤ] {G₁ G₂ : D ⥤ E} [G₁.CommShift ℤ] [G₂.CommShift ℤ] (τ : G₁ ⟶ G₂)
    [NatTrans.CommShift (Functor.whiskerLeft L τ) ℤ] : NatTrans.CommShift τ ℤ := by sorry
