-- Prove2me | Theorems.hex_a2.hex_1d.Thm_NUS_MinimalNUS_const_on_sides
-- name    : NUS.MinimalNUS.const_on_sides
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:22:04.196713+00:00
-- url     : https://prove2.me/theorems/a21d785e-495b-476c-b358-f4db6fffd64b
-- title:
--   Minimal NUS: const on sides
-- statement:
--   **The argmax step.**  On a *minimal* invariant rectangle, a rational vector whose pair
--   sums are `μ`-invariant over the rectangle is constant on each side: the argmax sets on the
--   two sides span an invariant sub-rectangle, which by minimality is everything.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L436-L492
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L436-L492

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.const_on_sides (S : MinimalNUS p n) (P : S.Pairing) {X' Y' : Finset (Fin n)}
    (hX' : X'.Nonempty) (hY' : Y'.Nonempty)
    (hinv : ∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y')
    (hmin : ∀ X'' Y'', X'' ⊆ X' → Y'' ⊆ Y' → X''.Nonempty → Y''.Nonempty →
      (∀ t ∈ rectangle X'' Y'', P.μ t ∈ rectangle X'' Y'') → X'' = X' ∧ Y'' = Y')
    (W : Fin n → ℚ)
    (hW : ∀ i ∈ X', ∀ j ∈ Y', pairSum W (P.μ s(i, j)) = pairSum W s(i, j)) :
    (∀ i₁ ∈ X', ∀ i₂ ∈ X', W i₁ = W i₂) ∧ ∀ j₁ ∈ Y', ∀ j₂ ∈ Y', W j₁ = W j₂ := by sorry
