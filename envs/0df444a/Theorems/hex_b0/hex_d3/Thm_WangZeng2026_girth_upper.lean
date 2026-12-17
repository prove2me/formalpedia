-- Prove2me | Theorems.hex_b0.hex_d3.Thm_WangZeng2026_girth_upper
-- name    : WangZeng2026.girth_upper
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:59:29.078482+00:00
-- url     : https://prove2.me/theorems/b0d3a5b5-2883-5c07-b2ec-1f31aed136d7
-- title:
--   Girth upper bound: a cycle of length g and δ+(D) >= k + g give a (k,1)-partition, so F^(g)(k,1) <= k + g
-- statement:
--   For k >= 1, if D has a directed cycle of length g and δ+(D) >= k + g, then D has a (k,1)-partition.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Section 5, before Theorem 7

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem girth_upper {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (k g : ℕ) (hk : 1 ≤ k) (f : Fin g → V) (hf : IsCycle D g f)
    (hd : MinOutGE D univ (k + g)) : HasPartition D k 1 := by
  sorry

end WangZeng2026
