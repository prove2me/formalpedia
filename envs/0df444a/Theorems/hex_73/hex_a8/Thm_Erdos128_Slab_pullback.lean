-- Prove2me | Theorems.hex_73.hex_a8.Thm_Erdos128_Slab_pullback
-- name    : Erdos128.Slab.pullback
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:55.001356+00:00
-- url     : https://prove2.me/theorems/73a8663a-d8ea-55f0-8449-bbee0e5a7966
-- title:
--   Pull-back
-- statement:
--   **Pull-back.** A half of the folded `C₅` gives a half of `G` with at most `B` more edge weight.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Slab.lean#L331-L420

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}

theorem Erdos128.Slab.pullback (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) {x : V → ℝ}
    (hx0 : ∀ v, 0 ≤ x v) (i : Fin 5) (z : Fin 5 → ℝ)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ merged (G := G) (c := c) x i j) (hzs : ∑ j, z j = 1 / 2) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ e5 z + B G c x := by sorry
