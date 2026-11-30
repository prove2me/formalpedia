-- Prove2me | Theorems.hex_60.hex_8e.Thm_Nikodym_LowerBound_isHomogeneous_of_forall_scaleEquiv_eq
-- name    : Nikodym.LowerBound.isHomogeneous_of_forall_scaleEquiv_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:08.004388+00:00
-- url     : https://prove2.me/theorems/608e706f-7b74-5963-b4e7-c1c7a1b4968e
-- title:
--   Lower Bound: is Homogeneous of forall scale Equiv eq
-- statement:
--   Node A07′: **over an infinite field, a polynomial multiplied by `u ^ e` under every scaling
--   `scaleEquiv u` is a form of degree `e`.** For a monomial `α` of degree `j ≠ e` with nonzero
--   coefficient `c`, comparing coefficients gives `u ^ j * c = u ^ e * c` for all `u ≠ 0`, so the
--   nonzero polynomial `X ^ j - X ^ e ∈ K[X]` has infinitely many roots.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L138-L163
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L138-L163

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.isHomogeneous_of_forall_scaleEquiv_eq [Infinite K] {F : MvPolynomial σ K} {e : ℕ}
    (h : ∀ u : Kˣ, scaleEquiv u F = C ((u : K) ^ e) * F) : F.IsHomogeneous e := by sorry
