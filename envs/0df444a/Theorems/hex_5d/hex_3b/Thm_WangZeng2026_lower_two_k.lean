-- Prove2me | Theorems.hex_5d.hex_3b.Thm_WangZeng2026_lower_two_k
-- name    : WangZeng2026.lower_two_k
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:26:12.737617+00:00
-- url     : https://prove2.me/theorems/5d3b741b-b739-5451-9d7c-8dffc0cdd1b9
-- title:
--   Corollary 2, lower bound: for k >= 3, F(k,1) >= 2k - 1
-- statement:
--   For k >= 3 there is a nonempty loopless digraph with minimum out-degree at least 2k - 2 and no (k,1)-partition.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Corollary 2

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem lower_two_k (k : ℕ) (hk : 3 ≤ k) :
    ∃ (n : ℕ) (D : Fin n → Fin n → Prop) (_ : DecidableRel D),
      0 < n ∧ Loopless D ∧ MinOutGE D univ (2 * k - 2) ∧ ¬ HasPartition D k 1 := by
  sorry

end WangZeng2026
