-- Prove2me | Theorems.hex_76.hex_6b.Thm_GaspariniIacopetta2026_theorem_1_attempts
-- name    : GaspariniIacopetta2026.theorem_1_attempts
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:29.001236+00:00
-- url     : https://prove2.me/theorems/766b3f7a-4f2d-5c19-9e7d-d1866ede41c3
-- title:
--   Theorem 1, Eq. (8): expected attempts at most sum 1/(q_t - eta_t)
-- statement:
--   If attempt j of round t (with any dependence on earlier failures) is within eta_t < q_t of an ideal attempt that succeeds with probability at least q_t, the expected number of attempts is at most sum_t 1/(q_t - eta_t).
-- source:
--   A. Gasparini, D. Iacopetta, Classical checkpoints in quantum reasoning: tight bounds on restart cost and reliability, arXiv:2612.07470 (2026), Theorem 1, Eq. (8)

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

namespace GaspariniIacopetta2026

open Finset

theorem theorem_1_attempts {C : Type*} [Fintype C] {T : ℕ}
    (O O' : Fin T → ℕ → Option C → ℝ) (q η : Fin T → ℝ)
    (hO : ∀ t j, IsDist (O t j)) (hO' : ∀ t j, IsDist (O' t j))
    (hq : ∀ t j, q t ≤ succ (O t j)) (hη : ∀ t j, tv (O t j) (O' t j) ≤ η t)
    (hlt : ∀ t, η t < q t) :
    ∑ t, expectedAttempts (fun j => succ (O' t j)) ≤ ∑ t, 1 / (q t - η t) := by
  sorry

end GaspariniIacopetta2026
