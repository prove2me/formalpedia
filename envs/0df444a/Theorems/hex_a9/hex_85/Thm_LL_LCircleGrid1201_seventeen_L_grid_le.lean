-- Prove2me | Theorems.hex_a9.hex_85.Thm_LL_LCircleGrid1201_seventeen_L_grid_le
-- name    : LL_LCircleGrid1201.seventeen_L_grid_le
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:54:44.449825+00:00
-- url     : https://prove2.me/theorems/a985e3d7-a6da-57f7-8dae-8ad17ba96fc9
-- title:
--   Values of $L(s,\chi)$ at 33 points of a circle around a low zero, modulus 17
-- statement:
--   Let $\chi$ be a primitive Dirichlet character modulo $q = 17$ such that $L(\rho_0, \chi) = 0$ for some $\rho_0$ with $|\rho_0 - c| < \tfrac{1}{100}$, where $c = \tfrac12 + 0.39131\, i$. Then $|L(c + \tfrac{101}{100} e^{i\pi k/16}, \chi)| \le \tfrac72$ for every integer $k$ with $|k| \le 16$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Metric Real

namespace LL_LCircleGrid1201
variable {q : ℕ} [NeZero q] in
theorem seventeen_L_grid_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ)
    (hk : |k| ≤ 16) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by sorry
end LL_LCircleGrid1201
