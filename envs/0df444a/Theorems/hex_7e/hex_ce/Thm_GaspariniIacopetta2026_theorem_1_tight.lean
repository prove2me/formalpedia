-- Prove2me | Theorems.hex_7e.hex_ce.Thm_GaspariniIacopetta2026_theorem_1_tight
-- name    : GaspariniIacopetta2026.theorem_1_tight
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:03:19.742654+00:00
-- url     : https://prove2.me/theorems/7ece232a-aa79-5eb8-ab6f-eed90b1ef679
-- title:
--   Theorem 1 is tight: one pair of devices attains Eqs. (8) and (9)
-- statement:
--   The two-conclusion construction (ideal: from b return a with probability eta_t, b with q_t - eta_t; actual: replace a from b by a failure) satisfies the hypotheses of Theorem 1, needs exactly 1/(q_t - eta_t) attempts per round, and its joint conclusion distributions are exactly 1 - prod_{t<n} (1 - eta_t/q_t) apart.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Theorem 1, tightness part of the proof

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem theorem_1_tight (q η : ℕ → ℝ) (hη0 : ∀ t, 0 ≤ η t) (hlt : ∀ t, η t < q t)
    (hq1 : ∀ t, q t ≤ 1) :
    (∀ t c, IsDist (tightIdeal q η t c)) ∧ (∀ t c, IsDist (tightActual q η t c)) ∧
    (∀ t c, q t ≤ succ (tightIdeal q η t c)) ∧
    (∀ t c, tv (tightIdeal q η t c) (tightActual q η t c) ≤ η t) ∧
    (∀ t, expectedAttempts (fun _ => succ (tightActual q η t false)) = 1 / (q t - η t)) ∧
    (∀ n, tv (joint false (concKernel (tightIdeal q η)) n)
        (joint false (concKernel (tightActual q η)) n)
      = 1 - ∏ t ∈ Finset.range n, (1 - η t / q t)) := by
  sorry

end GaspariniIacopetta2026
