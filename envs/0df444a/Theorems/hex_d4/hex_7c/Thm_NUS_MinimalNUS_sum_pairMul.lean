-- Prove2me | Theorems.hex_d4.hex_7c.Thm_NUS_MinimalNUS_sum_pairMul
-- name    : NUS.MinimalNUS.sum_pairMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:09:35.525514+00:00
-- url     : https://prove2.me/theorems/d47cdab9-c486-4321-b41e-220e7631df26
-- title:
--   Minimal NUS: sum pair Mul
-- statement:
--   The Minimal NUS construction uses the sum pair Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L99-L101
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L99-L101

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.sum_pairMul (t : Sym2 (Fin n)) : (S.pairMul t).sum = S.sumMap t := by sorry
