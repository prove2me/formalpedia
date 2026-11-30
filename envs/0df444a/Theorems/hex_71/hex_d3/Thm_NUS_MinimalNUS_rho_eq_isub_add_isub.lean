-- Prove2me | Theorems.hex_71.hex_d3.Thm_NUS_MinimalNUS_rho_eq_isub_add_isub
-- name    : NUS.MinimalNUS.rho_eq_isub_add_isub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:34:14.789934+00:00
-- url     : https://prove2.me/theorems/71d38a7e-0544-5735-87ea-b0e8ce686e8d
-- title:
--   Minimal NUS: rho eq isub add isub
-- statement:
--   The collision row of a rectangle pair splits as a sum of two near-unimodular parts,
--   one supported on each side.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L300-L305
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L300-L305

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.rho_eq_isub_add_isub (S : MinimalNUS p n) (P : S.Pairing) {i j i' j' : Fin n}
    (hEq : P.μ s(i, j) = s(i', j')) :
    S.rho P s(i, j) = fun k => isub i i' k + isub j j' k := by sorry
