-- Prove2me | Theorems.hex_6d.hex_43.Thm_Yamashita2026_opt_thm
-- name    : Yamashita2026.opt_thm
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:33:25.909945+00:00
-- url     : https://prove2.me/theorems/6d43a79f-d713-5fb0-beda-79d29c7751cf
-- title:
--   Theorem 2, optimality: lambda_1 lambda_2 / 4^(1/p) is the largest coefficient for which the strengthened relation holds for all observables
-- statement:
--   For d >= 2, a state rho, real p >= 1 and real c: if (1/4)|<[A,B]>|^2 + Cov(A,B)^2 + c ||[A,B]||_p^2 <= V(A)V(B) for all Hermitian A, B, then c <= lambda_1(rho) lambda_2(rho) / 4^(1/p).
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Theorem 2 (optimality), Section 2

import Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem opt_thm {d : ℕ} (hd : 2 ≤ d) (ρ : Mat d) (hρ : IsState ρ) (p : ℝ) (hp : 1 ≤ p) (c : ℝ)
    (hc : ∀ A B : Mat d, A.IsHermitian → B.IsHermitian →
      ‖expect ρ (comm A B)‖ ^ 2 / 4 + covariance ρ A B ^ 2 + c * schatten p (comm A B) ^ 2
        ≤ variance ρ A * variance ρ B) :
    c ≤ lam ρ 0 * lam ρ 1 / (4 : ℝ) ^ (1 / p) := by
  sorry

end Yamashita2026
