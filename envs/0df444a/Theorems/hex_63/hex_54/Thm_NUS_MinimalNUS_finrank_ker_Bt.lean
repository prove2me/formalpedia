-- Prove2me | Theorems.hex_63.hex_54.Thm_NUS_MinimalNUS_finrank_ker_Bt
-- name    : NUS.MinimalNUS.finrank_ker_Bt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:23:31.952434+00:00
-- url     : https://prove2.me/theorems/635484cc-b1e0-5369-8ff4-b0c7132a7c2f
-- title:
--   Minimal NUS: finrank ker Bt
-- statement:
--   The space of mod-`p` vectors orthogonal to `𝟙` and to `a` has dimension `n − 2`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L393-L404
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L393-L404

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
variable [Fact p.Prime]

theorem NUS.MinimalNUS.finrank_ker_Bt :
    Module.finrank (ZMod p) (LinearMap.ker (Bt S).mulVecLin) = n - 2 := by sorry
