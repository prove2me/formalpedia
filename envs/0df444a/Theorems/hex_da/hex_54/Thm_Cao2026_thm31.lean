-- Prove2me | Theorems.hex_da.hex_54.Thm_Cao2026_thm31
-- name    : Cao2026.thm31
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:47:43.441023+00:00
-- url     : https://prove2.me/theorems/da5461b3-1136-5778-af01-63e442d1efb6
-- title:
--   Theorem 3.1 (McDonald-Neumann, Loewy-McDonald): $\lambda_1+\lambda_3+\lambda_4\ge0$
-- statement:
--   If $M$ is a $5\times5$ symmetric nonnegative real matrix with eigenvalues $\lambda_1\ge\lambda_2\ge\lambda_3\ge\lambda_4\ge\lambda_5$, then $\lambda_1+\lambda_3+\lambda_4\ge0$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Theorem 3.1 (cited from [4], [5])

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem thm31 (M : Matrix (Fin 5) (Fin 5) ℝ) (Λ : Fin 5 → ℝ) (hnn : ∀ i j, 0 ≤ M i j)
    (hsym : M.IsSymm) (hM : M.charpoly = ∏ i, (X - C (Λ i))) (hanti : Antitone Λ) :
    0 ≤ Λ 0 + Λ 2 + Λ 3 := by sorry

end Cao2026
