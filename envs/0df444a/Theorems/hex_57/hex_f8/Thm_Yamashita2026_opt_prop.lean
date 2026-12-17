-- Prove2me | Theorems.hex_57.hex_f8.Thm_Yamashita2026_opt_prop
-- name    : Yamashita2026.opt_prop
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:36:56.191897+00:00
-- url     : https://prove2.me/theorems/57f8db1e-2fdc-52f6-9437-4579861dca4e
-- title:
--   Proposition 1, optimality: lambda_1 lambda_2 / 4^(1/p) is the largest coefficient c with V(A)V(B) >= c ||[A,B]||_p^2 for all observables
-- statement:
--   For d >= 2, a state rho and real p >= 1: if c ||[A,B]||_p^2 <= V(A)V(B) for all Hermitian A, B then c <= lambda_1(rho) lambda_2(rho) / 4^(1/p).
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Proposition 1 (optimality)

import Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
import Mathlib

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

theorem opt_prop {d : ℕ} (hd : 2 ≤ d) (ρ : Mat d) (hρ : IsState ρ) (p : ℝ) (hp : 1 ≤ p) (c : ℝ)
    (hc : ∀ A B : Mat d, A.IsHermitian → B.IsHermitian →
      c * schatten p (comm A B) ^ 2 ≤ variance ρ A * variance ρ B) :
    c ≤ lam ρ 0 * lam ρ 1 / (4 : ℝ) ^ (1 / p) := by
  sorry

end Yamashita2026
