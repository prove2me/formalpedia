-- Prove2me | Theorems.hex_d2.hex_ea.Thm_Domain_Recursive_reForallF_foldl_eq_one_iff
-- name    : Domain.Recursive.reForallF_foldl_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:36:17.451793+00:00
-- url     : https://prove2.me/theorems/d2eabfd7-ce3a-5deb-8d73-aacbc3fd1de1
-- title:
--   Recursive: re Forall F foldl eq one iff
-- statement:
--   **Core induction.** Threading witness code `w` through `l`, the final flag is `1` iff the start
--   flag was `1` and, position by position, the `k`-th witness of `decodeList w` satisfies `qc`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1209-L1270
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1209-L1270

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.reForallF_foldl_eq_one_iff (qc : ℕ → ℕ) :
    ∀ (l : List ℕ) (w flag : ℕ), flag ≤ 1 →
      ((List.foldl (reForallF qc) (Nat.pair w flag) l).unpair.2 = 1 ↔
        flag = 1 ∧ ∀ k, k < l.length →
          qc (Nat.pair ((decodeList w).getD k 0) (l.getD k 0)) = 1) := by sorry
