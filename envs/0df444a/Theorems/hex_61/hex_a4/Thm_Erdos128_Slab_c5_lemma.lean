-- Prove2me | Theorems.hex_61.hex_a4.Thm_Erdos128_Slab_c5_lemma
-- name    : Erdos128.Slab.c5_lemma
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:38.296295+00:00
-- url     : https://prove2.me/theorems/61a49005-6224-5910-ba9e-2b9a4c47b089
-- title:
--   The C₅ lemma
-- statement:
--   **The C₅ lemma.** If `m i₀ + m (i₀ + 2) ≥ Q` for some `i₀`, the `C₅` blow-up with weights `m` has a half `z` with `e5 z ≤ max 0 (1/50 - 3/20·(Q - 2/5))`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Slab.lean#L125-L165

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.c5_lemma (m : Fin 5 → ℝ) (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∑ j, m j = 1) (i₀ : Fin 5) :
    ∃ z : Fin 5 → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ m j) ∧ ∑ j, z j = 1 / 2 ∧
      e5 z ≤ max 0 (1 / 50 - 3 / 20 * (m i₀ + m (i₀ + 2) - 2 / 5)) := by sorry
