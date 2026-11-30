-- Prove2me | Theorems.hex_5a.hex_a8.Thm_NUS_MinimalNUS_finrank_span_modp_le
-- name    : NUS.MinimalNUS.finrank_span_modp_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:09:37.853042+00:00
-- url     : https://prove2.me/theorems/5aa826cc-f992-42e0-8b0a-f535904a4cd9
-- title:
--   Minimal NUS: finrank span modp le
-- statement:
--   **Lemma 1.3, second part.**  Mod `p`, the rows of the collision lattice span a space
--   of dimension at most `n − 2`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L417-L429
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L417-L429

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

theorem NUS.MinimalNUS.finrank_span_modp_le (P : S.Pairing) :
    Module.finrank (ZMod p)
      (Submodule.span (ZMod p) (Set.range (fun t => modp p (S.rho P t)))) ≤ n - 2 := by sorry
