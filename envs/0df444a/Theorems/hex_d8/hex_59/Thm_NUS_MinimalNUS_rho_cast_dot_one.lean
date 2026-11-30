-- Prove2me | Theorems.hex_d8.hex_59.Thm_NUS_MinimalNUS_rho_cast_dot_one
-- name    : NUS.MinimalNUS.rho_cast_dot_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:25.513855+00:00
-- url     : https://prove2.me/theorems/d8597b33-4a1f-544f-9185-d42012d7edb9
-- title:
--   Minimal NUS: rho cast dot one
-- statement:
--   The collision rows are orthogonal to the all-ones vector (over any ring).
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L156-L163
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L156-L163

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.rho_cast_dot_one {R : Type*} [CommRing R] (P : S.Pairing) (t : Sym2 (Fin n)) :
    (fun k => ((S.rho P t k : ℤ) : R)) ⬝ᵥ (fun _ => (1 : R)) = 0 := by sorry
