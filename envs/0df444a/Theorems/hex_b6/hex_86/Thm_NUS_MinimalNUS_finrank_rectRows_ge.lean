-- Prove2me | Theorems.hex_b6.hex_86.Thm_NUS_MinimalNUS_finrank_rectRows_ge
-- name    : NUS.MinimalNUS.finrank_rectRows_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:22:08.760459+00:00
-- url     : https://prove2.me/theorems/b686dba4-5f64-4620-96fb-6f41e6370a93
-- title:
--   Minimal NUS: finrank rect Rows ge
-- statement:
--   On a minimal invariant rectangle, the restricted collision rows have rank at least
--   the number of vertices minus two.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L496-L593
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L496-L593

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.finrank_rectRows_ge (S : MinimalNUS p n) (P : S.Pairing)
    {X' Y' : Finset (Fin n)} (hX' : X'.Nonempty) (hY' : Y'.Nonempty)
    (hinv : ∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y')
    (hmin : ∀ X'' Y'', X'' ⊆ X' → Y'' ⊆ Y' → X''.Nonempty → Y''.Nonempty →
      (∀ t ∈ rectangle X'' Y'', P.μ t ∈ rectangle X'' Y'') → X'' = X' ∧ Y'' = Y') :
    (X' ∪ Y').card - 2 ≤ Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun t : ↑(rectangle X' Y') =>
        fun k : ↑(X' ∪ Y') => ((S.rho P t.1 k.1 : ℤ) : ℚ)))) := by sorry
