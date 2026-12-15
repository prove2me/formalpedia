-- Prove2me | Theorems.hex_cc.hex_fd.Thm_Erdos528_root_b_le_connectiveConstant
-- name    : Erdos528.root_b_le_connectiveConstant
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:49.70331+00:00
-- url     : https://prove2.me/theorems/ccfdfcbf-9291-558c-8169-9516bc0c81eb
-- title:
--   Bridge lower bound
-- statement:
--   **Bridge lower bound.** `b(n)^{1/n} ≤ C_k` for every `n`: every exact count of bridges gives a rigorous lower bound on the connective constant.
--
--   _Role:_ part of the known results on Erdős Problem 528 (erdosproblems.com/528, open): the connective constant C_k of self-avoiding walks in ℤ^k exists and k ≤ C_k ≤ 2k − 1 (Hammersley–Morton), with rigorous upper bounds from exact walk counts and lower bounds from bridge counts. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean#L442-L458

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.root_b_le_connectiveConstant (hk : 1 ≤ k) (i : Fin k) {n : ℕ} (hn : n ≠ 0) :
    (b i n : ℝ) ^ (1 / (n : ℝ)) ≤ connectiveConstant k := by sorry
