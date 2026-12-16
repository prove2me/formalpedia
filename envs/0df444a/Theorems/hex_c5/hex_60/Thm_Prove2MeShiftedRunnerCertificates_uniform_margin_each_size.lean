-- Prove2me | Theorems.hex_c5.hex_60.Thm_Prove2MeShiftedRunnerCertificates_uniform_margin_each_size
-- name    : Prove2MeShiftedRunnerCertificates.uniform_margin_each_size
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T04:43:27.413654+00:00
-- url     : https://prove2.me/theorems/c56006cd-6c7a-553d-adfd-dff1d9411376
-- title:
--   Exact quantified certificate scope for forty sizes
-- statement:
--   For every integer n from 18 through 57 there exist n distinct positive integer speeds and n rational shifts in [0,1), with a uniform strict margin below 1/(n+1). At every real t at least one shifted runner has distance to an integer at most this margin. [Original source](https://arxiv.org/abs/2608.13599) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/shifted-lonely-runner-counterexamples/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/shifted-lonely-runner-counterexamples/REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/shifted-lonely-runner-counterexamples/FORMALIZATION.md)
-- source:
--   Zhang, Tight instances of the Lonely Runner Conjecture, Appendix A and its reference [5, Conjecture 1], https://arxiv.org/abs/2608.13599

import Definitions.hex_8e.hex_f8.Def_Prove2MeShiftedRunnerCertificates

open Prove2MeShiftedRunnerCertificates

open scoped BigOperators

theorem Prove2MeShiftedRunnerCertificates.uniform_margin_each_size (n : ℕ) (hl : 18 ≤ n) (hu : n ≤ 57) :
    ∃ v : Fin n ↪ ℕ, ∃ s : Fin n → ℚ, ∃ bound : ℝ,
      (∀ i, 0 < v i ∧ (s i : ℝ) ∈ Set.Ico (0 : ℝ) 1) ∧
      bound < 1/((n : ℝ)+1) ∧
      ∀ t : ℝ, ∃ i : Fin n, phaseDistance ((s i : ℝ)+(v i : ℝ)*t) ≤ bound := by sorry
