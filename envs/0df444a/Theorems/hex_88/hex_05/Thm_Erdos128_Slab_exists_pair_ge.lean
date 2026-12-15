-- Prove2me | Theorems.hex_88.hex_05.Thm_Erdos128_Slab_exists_pair_ge
-- name    : Erdos128.Slab.exists_pair_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:55.644168+00:00
-- url     : https://prove2.me/theorems/88058037-f0bd-52c3-997e-20726fd5bf8b
-- title:
--   Some pair of non-adjacent positions carries at least 2/5
-- statement:
--   Some pair of non-adjacent positions carries at least `2/5`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L63-L74

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.exists_pair_ge {x : V → ℝ} (hx1 : ∑ v, x v = 1) (f : V → Fin 5) :
    ∃ i, 2 / 5 ≤ mass f x i + mass f x (i + 2) := by sorry
