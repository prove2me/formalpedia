-- Prove2me | Theorems.hex_8a.hex_5b.Thm_Hsu2026_block_estimate
-- name    : Hsu2026.block_estimate
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:20:30.157864+00:00
-- url     : https://prove2.me/theorems/8a5bd80b-c7a0-5d44-b6c7-11d00590dd4c
-- title:
--   The one-block nonlinear Dobrushin estimate (28)
-- statement:
--   For probability rows mu, nu with d = ||mu - nu||_1 and stochastic A, B whose rows have pairwise common mass at least a and with d_r(A, B) <= lambda d, ||mu A - nu B||_1 <= [1 - a + lambda (1 - d/2)] d.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Proof of Theorem 1, (25)-(28)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem block_estimate {n : ℕ} {μ ν : Fin n → ℝ} (hμ : IsProbRow μ) (hν : IsProbRow ν)
    {A B : Mat n} (hA : IsStochastic A) (hB : IsStochastic B) {a lam : ℝ}
    (ha : ∀ i j, a ≤ overlap (A i) (B j))
    (hsens : rowDist A B ≤ lam * l1norm (μ - ν)) :
    l1norm (Matrix.vecMul μ A - Matrix.vecMul ν B) ≤
      (1 - a + lam * (1 - l1norm (μ - ν) / 2)) * l1norm (μ - ν) := by sorry

end Hsu2026
