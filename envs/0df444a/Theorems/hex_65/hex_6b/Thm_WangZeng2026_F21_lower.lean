-- Prove2me | Theorems.hex_65.hex_6b.Thm_WangZeng2026_F21_lower
-- name    : WangZeng2026.F21_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:21:50.617539+00:00
-- url     : https://prove2.me/theorems/656b0d51-c5a0-5ef6-b913-c6b888d05520
-- title:
--   Corollary 2, lower bound: F(2,1) >= 4
-- statement:
--   There is a nonempty loopless digraph with minimum out-degree at least 3 and no (2,1)-partition.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Corollary 2

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem F21_lower : ∃ (n : ℕ) (D : Fin n → Fin n → Prop) (_ : DecidableRel D),
    0 < n ∧ Loopless D ∧ MinOutGE D univ 3 ∧ ¬ HasPartition D 2 1 := by
  sorry

end WangZeng2026
