-- Prove2me | Theorems.hex_9c.hex_64.Thm_NUS_MinimalNUS_isPairFrom_pairMul
-- name    : NUS.MinimalNUS.isPairFrom_pairMul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:44.877582+00:00
-- url     : https://prove2.me/theorems/9c648250-cf6d-5b9f-bf24-0f076bdce8de
-- title:
--   Minimal NUS: is Pair From pair Mul
-- statement:
--   The Minimal NUS construction uses the is Pair From pair Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L91-L97
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L91-L97

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.isPairFrom_pairMul (t : Sym2 (Fin n)) : IsPairFrom S.carrier (S.pairMul t) := by sorry
