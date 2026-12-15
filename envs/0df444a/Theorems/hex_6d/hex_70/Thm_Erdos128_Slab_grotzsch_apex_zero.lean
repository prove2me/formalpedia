-- Prove2me | Theorems.hex_6d.hex_70.Thm_Erdos128_Slab_grotzsch_apex_zero
-- name    : Erdos128.Slab.grotzsch_apex_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:34.508997+00:00
-- url     : https://prove2.me/theorems/6d7027be-54fa-5abb-98ea-7002eb2cca67
-- title:
--   Apex weight 0
-- statement:
--   **Apex weight 0.** If the apex carries no weight, some half has edge weight at most `1/50`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Grotzsch.lean#L65-L76

import Mathlib
import Definitions.hex_94.hex_15.Def_E128_Grotzsch

open Erdos128
open Erdos128.Slab
open Finset

theorem Erdos128.Slab.grotzsch_apex_zero (x : Fin 11 → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hz : x 10 = 0) :
    ∃ y : Fin 11 → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW grotzsch y ≤ 1 / 50 := by sorry
