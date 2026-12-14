-- Prove2me | Theorems.hex_70.hex_ec.Thm_GaspariniIacopetta2026_proposition_1
-- name    : GaspariniIacopetta2026.proposition_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:53.898957+00:00
-- url     : https://prove2.me/theorems/70ecbf0d-6309-5b2b-ba68-40895a12e31c
-- title:
--   Proposition 1: the ideal device needs at most sum 1/q_t attempts
-- statement:
--   If every attempt of round t succeeds with probability in [q_t, 1], q_t > 0, the expected number of attempts is at most sum_t 1/q_t, with equality when every attempt succeeds with probability exactly q_t.
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Proposition 1, Eq. (2)

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem proposition_1 {T : ℕ} (s : Fin T → ℕ → ℝ) (q : Fin T → ℝ) (hq : ∀ t, 0 < q t)
    (hs : ∀ t j, q t ≤ s t j ∧ s t j ≤ 1) :
    ∑ t, expectedAttempts (s t) ≤ ∑ t, 1 / q t ∧
      ((∀ t j, s t j = q t) → ∑ t, expectedAttempts (s t) = ∑ t, 1 / q t) := by
  sorry

end GaspariniIacopetta2026
