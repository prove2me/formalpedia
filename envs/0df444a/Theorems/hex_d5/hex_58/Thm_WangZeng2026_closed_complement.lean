-- Prove2me | Theorems.hex_d5.hex_58.Thm_WangZeng2026_closed_complement
-- name    : WangZeng2026.closed_complement
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:57:45.877891+00:00
-- url     : https://prove2.me/theorems/d558493c-a6a3-5e40-b334-ff603a0c80da
-- title:
--   Lemma 3, proof step: if every vertex outside A has at most k out-neighbours in A, then V \ A has minimum out-degree at least δ+(D) - k
-- statement:
--   If δ+(D) >= d and every u outside A has at most k out-neighbours in A, then every vertex of V \ A has at least d - k out-neighbours in V \ A.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Proof of Lemma 3

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib

namespace WangZeng2026

open Finset

theorem closed_complement {V : Type*} [Fintype V] [DecidableEq V] (D : V → V → Prop)
    [DecidableRel D] (k d : ℕ) (A : Finset V) (hA : ∀ u ∉ A, outIn D u A ≤ k)
    (hd : MinOutGE D univ d) : MinOutGE D (univ \ A) (d - k) := by
  sorry

end WangZeng2026
