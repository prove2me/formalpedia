-- Prove2me | Theorems.hex_9e.hex_f2.Thm_Erdos128_Slab_half_target
-- name    : Erdos128.Slab.half_target
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:17.777571+00:00
-- url     : https://prove2.me/theorems/9ef21511-13de-51dc-9f17-c5b3a09da5bf
-- title:
--   One of the ten halves
-- statement:
--   One of the ten halves: classes `i`, `i+2` whole, and `1/2 - P_i` from class `i+3` (if `b`) or `i+4` (if not).
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/StrongSlab.lean#L220-L265

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in

theorem Erdos128.Slab.half_target {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (i : Fin 5) (b : Bool)
    (ht0 : 0 ≤ 1 / 2 - pairW f x i) (ht3 : 1 / 2 - pairW f x i ≤ mass f x (i + 3))
    (ht4 : 1 / 2 - pairW f x i ≤ mass f x (i + 4)) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ (1 / 2 - pairW f x i) * (if b then mass f x (i + 2) else mass f x i) +
        badIn G f (if b then {i, i + 2, i + 3} else {i, i + 2, i + 4}) x := by sorry
