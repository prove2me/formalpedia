-- Prove2me | Theorems.hex_bd.hex_bd.Thm_LL_CritZeroGrid1201_seventeen_deriv_bound
-- name    : LL_CritZeroGrid1201.seventeen_deriv_bound
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:55:10.699318+00:00
-- url     : https://prove2.me/theorems/bdbd5179-6daa-5fa1-9ce3-ce1b33bd2255
-- title:
--   Derivative bound on the critical line, modulus 17
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 17$ and every real $t$ with $0 \le t \le 1$, $|L'(\tfrac12 + ti, \chi)| \le 2$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Set

namespace LL_CritZeroGrid1201
variable {q : ℕ} [NeZero q] in
theorem seventeen_deriv_bound (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, t⟩‖ ≤ 2 := by sorry
end LL_CritZeroGrid1201
