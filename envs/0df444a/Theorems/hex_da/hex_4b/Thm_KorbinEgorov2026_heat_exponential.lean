-- Prove2me | Theorems.hex_da.hex_4b.Thm_KorbinEgorov2026_heat_exponential
-- name    : KorbinEgorov2026.heat_exponential
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:48.62637+00:00
-- url     : https://prove2.me/theorems/da4be63d-14ff-56ea-ae88-4ff36fd3d980
-- title:
--   Section 6.1: heat equation with kernel beta e^(alpha t)
-- statement:
--   The family s^2 + (lambda_k - alpha) s - (beta + lambda_k alpha), lambda_k = pi^2 k^2, k >= 1, is uniformly Hurwitz stable iff alpha < 0 and lambda_1 alpha + beta < 0 (as in Li et al. 2024, Theorem 1.1).
-- source:
--   A. Korbin, A. Egorov, Uniform Hurwitz Stability of Polynomial Families with Unbounded Coefficients, arXiv:2612.11199 (2026), Section 6.1

import Definitions.hex_5f.hex_f0.Def_KorbinEgorov2026_Defs
import Mathlib

namespace KorbinEgorov2026

open Polynomial Finset

theorem heat_exponential (α β : ℝ) :
    IsUniformlyHurwitz (heatFamily α β) ↔ α < 0 ∧ lam 1 * α + β < 0 := by
  sorry

end KorbinEgorov2026
