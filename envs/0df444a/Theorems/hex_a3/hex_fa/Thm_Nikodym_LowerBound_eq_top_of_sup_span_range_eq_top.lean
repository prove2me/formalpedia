-- Prove2me | Theorems.hex_a3.hex_fa.Thm_Nikodym_LowerBound_eq_top_of_sup_span_range_eq_top
-- name    : Nikodym.LowerBound.eq_top_of_sup_span_range_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:12:48.574151+00:00
-- url     : https://prove2.me/theorems/a3face93-ffe6-5b6c-9067-3ebf2c4217b3
-- title:
--   Lower Bound: eq top of sup span range eq top
-- statement:
--   Blueprint A02: if `J ⊔ (y) = ⊤` for a homogeneous `J` and linear forms `y`, then `J = ⊤`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L203-L208
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L203-L208

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.eq_top_of_sup_span_range_eq_top {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (h : J ⊔ Ideal.span (Set.range y) = ⊤) : J = ⊤ := by sorry
