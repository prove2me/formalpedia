-- Prove2me | Theorems.hex_d3.hex_44.Thm_NUS_MinimalNUS_pairSum_a
-- name    : NUS.MinimalNUS.pairSum_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:39.301394+00:00
-- url     : https://prove2.me/theorems/d34410a8-ce81-5c03-b30f-cf65b1851a5d
-- title:
--   Minimal NUS: pair Sum a
-- statement:
--   The Minimal NUS construction uses the pair Sum a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L81-L83
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L81-L83

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.pairSum_a (t : Sym2 (Fin n)) : pairSum (fun i => S.a i) t = S.sumMap t := by sorry
