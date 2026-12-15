-- Prove2me | Theorems.hex_a5.hex_f6.Thm_Erdos128_Slab_count_target
-- name    : Erdos128.Slab.count_target
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:52.452863+00:00
-- url     : https://prove2.me/theorems/a5f6671e-7974-585a-a827-329e386c3ed3
-- title:
--   Each vertex lands in positions i, i+2 for at least 2 targets i, and vertices of U for at least 3
-- statement:
--   Each vertex lands in positions `i, i+2` for at least 2 targets `i`, and vertices of `U` for at least 3.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Slab.lean#L264-L280

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}

theorem Erdos128.Slab.count_target (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (v : V) :
    ((if v ∈ U G c then 3 else 2 : ℕ) : ℝ) ≤
      ((univ.filter fun i => fold G c i v = i ∨ fold G c i v = i + 2).card : ℝ) := by sorry
