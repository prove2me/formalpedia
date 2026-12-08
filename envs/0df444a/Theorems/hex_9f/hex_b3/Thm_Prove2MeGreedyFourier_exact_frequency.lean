-- Prove2me | Theorems.hex_9f.hex_b3.Thm_Prove2MeGreedyFourier_exact_frequency
-- name    : Prove2MeGreedyFourier.exact_frequency
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:53:46.486646+00:00
-- url     : https://prove2.me/theorems/9fb34c56-3aeb-569d-aa87-395a8088f82c
-- title:
--   Exact Fourier magnitude for every positive frequency
-- statement:
--   At every positive integer frequency l with dyadic valuation k, the absolute Fourier sum through the first n points equals 2^(k+1) times the distance from n/2^(k+1) to the nearest integer. [Archived original source](https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=25) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-greedy-fourier/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-greedy-fourier/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/SteinerbergerGreedy.lean)
-- source:
--   Stefan Steinerberger, Some Open Problems, §20 in the March 31, 2026 revision and §23, p. 25 in the archived January 6, 2025 revision, https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=25

import Definitions.hex_41.hex_56.Def_Prove2MeGreedyFourier

open Prove2MeGreedyFourier

open scoped BigOperators

theorem Prove2MeGreedyFourier.exact_frequency (x : ℕ → ℝ) (hx : Greedy x) (n l : ℕ) (hl : 0 < l) :
    let d := (2 : ℝ)^(padicValNat 2 l+1)
    ‖fourierSum x n l‖ = d * distToInteger ((n : ℝ)/d) := by sorry
