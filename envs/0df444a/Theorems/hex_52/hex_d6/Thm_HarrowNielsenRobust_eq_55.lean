-- Prove2me | Theorems.hex_52.hex_d6.Thm_HarrowNielsenRobust_eq_55
-- name    : HarrowNielsenRobust.eq_55
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:48.165381+00:00
-- url     : https://prove2.me/theorems/52d64844-884d-503f-904f-63d38d80c984
-- title:
--   Eq. (55) — $R_r(U)=d_Ad_Bu_1u_2$ for every unitary $U$
-- statement:
--   For every unitary $U$ on $A\otimes B$ with operator-Schmidt coefficients ordered $u_1\ge u_2\ge\dots\ge0$ ($u_2=0$ if $U$ has Schmidt rank one), the random robustness of the gate $U(\rho)=U\rho U^\dagger$ is
--   $$R_r(U)=d_Ad_Bu_1u_2.\qquad(55)$$
--
--   Differences from the source:
--   - encoding: Schmidt coefficients u_1 ≥ u_2 ≥ … ≥ 0 → opSchmidt U j: singular values of the realigned coefficient matrix, sorted decreasingly, padded with zeros (index 0 = u_1); reason: the construction of Eq. (2) (p. 2); padding gives u_2 = 0 for Schmidt rank 1
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Eq. (55), p. 9

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Eq. (55), arXiv:quant-ph/0301108v1, p. 9. For every unitary `U` on `A ⊗ B` with
operator-Schmidt coefficients `u_1 ≥ u_2 ≥ … ≥ 0` (padded with zeros), the random robustness of the
gate is `R_r(U) = d_A d_B u_1 u_2`. -/
theorem eq_55 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (U : Matrix (a × b) (a × b) ℂ) (hU : U ∈ Matrix.unitaryGroup (a × b) ℂ) :
    randomRob (adU U) =
      ENNReal.ofReal ((Fintype.card a : ℝ) * Fintype.card b * opSchmidt U 0 * opSchmidt U 1) := by sorry

end HarrowNielsenRobust
