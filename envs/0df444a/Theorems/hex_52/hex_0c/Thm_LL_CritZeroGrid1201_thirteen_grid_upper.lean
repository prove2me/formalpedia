-- Prove2me | Theorems.hex_52.hex_0c.Thm_LL_CritZeroGrid1201_thirteen_grid_upper
-- name    : LL_CritZeroGrid1201.thirteen_grid_upper
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:55:00.257601+00:00
-- url     : https://prove2.me/theorems/520ccf5e-3b8f-5764-a50b-4230c4562733
-- title:
--   Grid lower bound above the low zero, modulus 13
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 13$ and every natural number $k < 11$, $|L(\tfrac12 + (\tfrac{89396}{100000} + \tfrac{2k+1}{200}) i, \chi)| \ge \tfrac{1}{100}$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Set

namespace LL_CritZeroGrid1201
variable {q : ℕ} [NeZero q] in
theorem thirteen_grid_upper (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (k : ℕ) (hk : k < 11) :
    1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 89396 / 100000 + (2 * k + 1) * (1 / 200)⟩‖ := by sorry
end LL_CritZeroGrid1201
