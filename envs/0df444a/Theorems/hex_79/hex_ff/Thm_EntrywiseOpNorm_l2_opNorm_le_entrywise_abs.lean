-- Prove2me | Theorems.hex_79.hex_ff.Thm_EntrywiseOpNorm_l2_opNorm_le_entrywise_abs
-- name    : EntrywiseOpNorm.l2_opNorm_le_entrywise_abs
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T07:18:08.127244+00:00
-- url     : https://prove2.me/theorems/79fffe42-3910-5185-94fe-3be03e1ff70f
-- title:
--   The entrywise modulus dominates the operator norm
-- statement:
--   Let $G$ be a square complex matrix and let $|G|$ denote its **entrywise** modulus, the matrix
--   with entries $|G|_{ij} = |G_{ij}|$ (not the positive-semidefinite factor $\sqrt{G^\dagger G}$).
--   Then the $\ell^2$ operator norms satisfy
--   $$\|G\|_\infty \le \big\||G|\big\|_\infty .$$
--
--   Equivalently: replacing every entry of a matrix by its absolute value can only increase the
--   operator norm. The inequality can be strict — for $G=\begin{pmatrix}1&1\\1&-1\end{pmatrix}$
--   one has $\|G\|=\sqrt2$ while $\||G|\|=2$.
-- source:
--   Extracted from a formalisation of Theorem IV.1 of Beigi-Koenig, arXiv:1101.1065 (the instantaneous-measurement bound), now in progress as QAlgorithms.Papers.Independent.Intake100.P57.instantaneous_identification_bound. Mathlib carries the L2 operator norm on matrices (scope Matrix.Norms.L2Operator) with the C*-identity, submultiplicativity and the mulVec bound, but neither of these facts. Mathlib has no comparison between a matrix and its entrywise modulus.

import Mathlib

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator

namespace EntrywiseOpNorm

/-- The L2 operator norm of a matrix is at most that of its entrywise modulus. -/
theorem l2_opNorm_le_entrywise_abs {n : Type} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) :
    ‖G‖ ≤ ‖(Matrix.of fun i j => ((‖G i j‖ : ℝ) : ℂ) : Matrix n n ℂ)‖ := by sorry

end EntrywiseOpNorm

end
