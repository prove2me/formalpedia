-- Prove2me | Theorems.hex_4f.hex_cc.Thm_NUS_MinimalNUS_sum_subtype_mul_eq_dot
-- name    : NUS.MinimalNUS.sum_subtype_mul_eq_dot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:35:30.832799+00:00
-- url     : https://prove2.me/theorems/4fcc4798-3398-47c1-9d08-f407cf495b3a
-- title:
--   Minimal NUS: sum subtype mul eq dot
-- statement:
--   For a vector supported inside `U`, the dot product computed over the coordinates in `U`
--   agrees with the full dot product.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L374-L379
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L374-L379

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.sum_subtype_mul_eq_dot {R : Type*} [CommRing R] {U : Finset (Fin n)} {v : Fin n → ℤ}
    (hsupp : ∀ k, k ∉ U → v k = 0) (w : Fin n → R) :
    ∑ k : ↥U, w k.1 * ((v k.1 : ℤ) : R) = (fun k => ((v k : ℤ) : R)) ⬝ᵥ w := by sorry
