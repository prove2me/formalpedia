-- Prove2me | Theorems.hex_7b.hex_a3.Thm_WangZeng2026_criterion
-- name    : WangZeng2026.criterion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:58:37.169788+00:00
-- url     : https://prove2.me/theorems/7ba38494-9cce-5c25-a165-aa7753b86b6e
-- title:
--   Partition criterion: with δ+(D) >= k, a (k,1)-partition exists iff a cycle avoids a subdigraph of minimum out-degree k
-- statement:
--   For k >= 1 and a loopless digraph with δ+(D) >= k: D has a (k,1)-partition if and only if there are a directed cycle C and a nonempty set H with δ+(D[H]) >= k and V(C) ∩ H empty.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Section 2, the criterion

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem criterion {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (k : ℕ) (hk : 1 ≤ k) (hl : Loopless D) (hd : MinOutGE D univ k) :
    HasPartition D k 1 ↔ ∃ (g : ℕ) (f : Fin g → V) (H : Finset V),
      IsCycle D g f ∧ H.Nonempty ∧ MinOutGE D H k ∧ ∀ i, f i ∉ H := by
  sorry

end WangZeng2026
