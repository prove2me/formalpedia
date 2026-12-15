-- Prove2me | Theorems.hex_a7.hex_8f.Thm_Erdos528_f_succ_succ_le
-- name    : Erdos528.f_succ_succ_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:49.528407+00:00
-- url     : https://prove2.me/theorems/a78f6fe2-e03c-5124-abfc-91dbe28a407e
-- title:
--   Each self-avoiding walk of n + 1 steps extends in at most 2k - 1 ways
-- statement:
--   Each self-avoiding walk of `n + 1` steps extends in at most `2k - 1` ways.
--
--   _Role:_ part of the known results on Erdős Problem 528 (erdosproblems.com/528, open): the connective constant C_k of self-avoiding walks in ℤ^k exists and k ≤ C_k ≤ 2k − 1 (Hammersley–Morton), with rigorous upper bounds from exact walk counts and lower bounds from bridge counts. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean#L185-L211

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.f_succ_succ_le (n k : ℕ) : f (n + 2) k ≤ (2 * k - 1) * f (n + 1) k := by sorry
