-- Prove2me | Theorems.hex_60.hex_61.Thm_Erdos528_erdos_528_known
-- name    : Erdos528.erdos_528_known
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:32:49.764032+00:00
-- url     : https://prove2.me/theorems/60616857-9a08-531e-8762-0eb4c6e5d080
-- title:
--   Erdős Problem 528
-- statement:
--   **Erdős Problem 528** (open): determine `C_k`. What is known and proved here: the limit exists and `k ≤ C_k ≤ 2k - 1`.
--
--   _Role:_ part of the known results on Erdős Problem 528 (erdosproblems.com/528, open): the connective constant C_k of self-avoiding walks in ℤ^k exists and k ≤ C_k ≤ 2k − 1 (Hammersley–Morton), with rigorous upper bounds from exact walk counts and lower bounds from bridge counts. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem528/Erdos528/Basic.lean#L462-L467

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic

open Finset Filter Topology
open Erdos528
variable {k : ℕ}

theorem Erdos528.erdos_528_known (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (connectiveConstant k)) ∧
      (k : ℝ) ≤ connectiveConstant k ∧ connectiveConstant k ≤ 2 * k - 1 := by sorry
