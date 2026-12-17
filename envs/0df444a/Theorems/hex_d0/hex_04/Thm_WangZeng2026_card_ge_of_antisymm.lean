-- Prove2me | Theorems.hex_d0.hex_04.Thm_WangZeng2026_card_ge_of_antisymm
-- name    : WangZeng2026.card_ge_of_antisymm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:05:50.501555+00:00
-- url     : https://prove2.me/theorems/d004de15-039b-51a8-8d3c-ddedc4c1815a
-- title:
--   Counting step: in a loopless digraph without opposite arcs, a nonempty set of minimum out-degree d has at least 2d + 1 vertices
-- statement:
--   If D is loopless with no pair of opposite arcs, S is nonempty and every vertex of S has at least d out-neighbours in S, then |S| >= 2d + 1 (from d|S| <= C(|S|,2)).
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Section 5, the tournament example

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem card_ge_of_antisymm {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (hl : Loopless D) (ha : ∀ x y, D x y → ¬ D y x) (S : Finset V)
    (hS : S.Nonempty) (d : ℕ) (hd : MinOutGE D S d) : 2 * d + 1 ≤ S.card := by
  sorry

end WangZeng2026
