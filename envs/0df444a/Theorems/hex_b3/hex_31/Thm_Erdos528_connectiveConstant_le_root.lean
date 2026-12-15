-- Prove2me | Theorems.hex_b3.hex_31.Thm_Erdos528_connectiveConstant_le_root
-- name    : Erdos528.connectiveConstant_le_root
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:46.730576+00:00
-- url     : https://prove2.me/theorems/b331dd93-4b34-505c-8d10-bba3be6f9523
-- title:
--   C_k is the infimum of f(n, k)^{1/n}
-- statement:
--   `C_k` is the infimum of `f(n, k)^{1/n}`: every exact count gives a rigorous upper bound.
--
--   _Role:_ part of the known results on Erdős Problem 528 (erdosproblems.com/528, open): the connective constant C_k of self-avoiding walks in ℤ^k exists and k ≤ C_k ≤ 2k − 1 (Hammersley–Morton), with rigorous upper bounds from exact walk counts and lower bounds from bridge counts. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean#L285-L289

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.connectiveConstant_le_root (hk : 1 ≤ k) {n : ℕ} (hn : n ≠ 0) :
    connectiveConstant k ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) := by sorry
