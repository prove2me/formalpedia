-- Prove2me | Theorems.hex_6d.hex_90.Thm_LL_CritZeroGrid1201_seventeen_grid_lower
-- name    : LL_CritZeroGrid1201.seventeen_grid_lower
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:55:21.379935+00:00
-- url     : https://prove2.me/theorems/6d9045ff-6a41-5f27-96ed-ad24232668f2
-- title:
--   Grid lower bound below the low zero, modulus 17
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 17$ and every natural number $k < 64$, $|L(\tfrac12 + (2k+1)\tfrac{763}{256000} i, \chi)| \ge \tfrac{8}{1000}$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Set

namespace LL_CritZeroGrid1201
variable {q : ℕ} [NeZero q] in
theorem seventeen_grid_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17)
    (k : ℕ) (hk : k < 64) :
    8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (763 / 256000)⟩‖ := by sorry
end LL_CritZeroGrid1201
