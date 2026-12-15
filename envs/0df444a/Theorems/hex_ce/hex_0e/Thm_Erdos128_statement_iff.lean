-- Prove2me | Theorems.hex_ce.hex_0e.Thm_Erdos128_statement_iff
-- name    : Erdos128.statement_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:27.130577+00:00
-- url     : https://prove2.me/theorems/ce0e1777-08ef-59b3-b4b7-14974e108070
-- title:
--   Unfolding the statement of Erdős Problem 128
-- statement:
--   `Statement` (Erdős Problem 128 in the form used here) holds if and only if every finite graph `G` that is dense on halves (every set of `⌊n/2⌋` vertices spans more than `n²/50` edges; `DenseOnHalves G`) contains a triangle.
--
--   _Role:_ the statement of Erdős Problem 128 (erdosproblems.com/128). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Basic.lean#L30-L32

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic

open Erdos128
open SimpleGraph

theorem Erdos128.statement_iff :
    Statement ↔ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      DenseOnHalves G → ¬ G.CliqueFree 3 := by sorry
