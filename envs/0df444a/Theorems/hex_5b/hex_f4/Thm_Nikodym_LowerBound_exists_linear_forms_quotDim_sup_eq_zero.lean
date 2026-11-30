-- Prove2me | Theorems.hex_5b.hex_f4.Thm_Nikodym_LowerBound_exists_linear_forms_quotDim_sup_eq_zero
-- name    : Nikodym.LowerBound.exists_linear_forms_quotDim_sup_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:01.178365+00:00
-- url     : https://prove2.me/theorems/5bf41545-889f-58f5-8e50-3823410cf6c9
-- title:
--   Lower Bound: exists linear forms quot Dim sup eq zero
-- statement:
--   Blueprint A02.e: **iterating A02.d.** For `K` infinite and `J ≠ ⊤` homogeneous with
--   `quotDim J ≤ k`, there are `k` linear forms `y` with `quotDim (J ⊔ (y)) = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L283-L322
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L283-L322

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.exists_linear_forms_quotDim_sup_eq_zero [Infinite K] :
    ∀ (k : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), J ≠ ⊤ →
      J.IsHomogeneous (homogeneousSubmodule (Fin n) K) → quotDim J ≤ k →
      ∃ y : Fin k → MvPolynomial (Fin n) K,
        (∀ i, (y i).IsHomogeneous 1) ∧ quotDim (J ⊔ Ideal.span (Set.range y)) = 0
  := by sorry
