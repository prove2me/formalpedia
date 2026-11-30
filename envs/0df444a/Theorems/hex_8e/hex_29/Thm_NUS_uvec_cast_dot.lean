-- Prove2me | Theorems.hex_8e.hex_29.Thm_NUS_uvec_cast_dot
-- name    : NUS.uvec_cast_dot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:04.302423+00:00
-- url     : https://prove2.me/theorems/8e29db7c-c2cd-4461-ba4a-24fb8247131d
-- title:
--   NUS: uvec cast dot
-- statement:
--   The fundamental computation: `⟨u_t, x⟩` is the pair sum of `x` at `t`
--   (after extending scalars along `ℤ → R`).
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L46-L52
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L46-L52

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}

theorem NUS.uvec_cast_dot {R : Type*} [CommRing R] (t : Sym2 (Fin n)) (x : Fin n → R) :
    (fun k => ((uvec t k : ℤ) : R)) ⬝ᵥ x = pairSum x t := by sorry
