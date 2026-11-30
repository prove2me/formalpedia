-- Prove2me | Theorems.hex_78.hex_17.Thm_NUS_MinimalNUS_mem_ker_Bt_of_orth
-- name    : NUS.MinimalNUS.mem_ker_Bt_of_orth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:23:45.692256+00:00
-- url     : https://prove2.me/theorems/78174a15-c8fb-4b2f-99eb-e4a223132fb2
-- title:
--   Minimal NUS: mem ker Bt of orth
-- statement:
--   The Minimal NUS construction uses the mem ker Bt of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L406-L413
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L406-L413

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

theorem NUS.MinimalNUS.mem_ker_Bt_of_orth {y : Fin n → ZMod p}
    (h1 : y ⬝ᵥ (fun _ => (1 : ZMod p)) = 0) (ha : y ⬝ᵥ (fun i => S.a i) = 0) :
    y ∈ LinearMap.ker (Bt S).mulVecLin := by sorry
