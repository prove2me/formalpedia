-- Prove2me | Theorems.hex_60.hex_89.Thm_Erdos528_connectiveConstant_le
-- name    : Erdos528.connectiveConstant_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:49.795793+00:00
-- url     : https://prove2.me/theorems/6089b399-2926-5feb-8d87-82684d48ff02
-- title:
--   The trivial upper bound C_k ≤ 2k - 1
-- statement:
--   The trivial upper bound `C_k ≤ 2k - 1`.
--
--   _Role:_ part of the known results on Erdős Problem 528 (erdosproblems.com/528, open): the connective constant C_k of self-avoiding walks in ℤ^k exists and k ≤ C_k ≤ 2k − 1 (Hammersley–Morton), with rigorous upper bounds from exact walk counts and lower bounds from bridge counts. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean#L302-L320

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.connectiveConstant_le (hk : 1 ≤ k) : connectiveConstant k ≤ 2 * k - 1 := by sorry
