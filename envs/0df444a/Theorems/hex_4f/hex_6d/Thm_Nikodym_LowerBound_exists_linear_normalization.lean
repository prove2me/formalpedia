-- Prove2me | Theorems.hex_4f.hex_6d.Thm_Nikodym_LowerBound_exists_linear_normalization
-- name    : Nikodym.LowerBound.exists_linear_normalization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:32:57.261111+00:00
-- url     : https://prove2.me/theorems/4f6d281f-e227-4083-b9fa-4622cbb1990c
-- title:
--   Lower Bound: exists linear normalization
-- statement:
--   Blueprint A02: **linear Noether normalization of a standard graded algebra.** For `K` infinite
--   and `J ≠ ⊤` a homogeneous ideal of `Q = MvPolynomial (Fin n) K`, there are `quotDim J` linear forms
--   `y i` such that `MvPolynomial.aeval (mk J ∘ y) : MvPolynomial (Fin (quotDim J)) K →ₐ[K] Q ⧸ J` is
--   injective and `𝔪ₙ ^ N ≤ J ⊔ span (range y)` for some `N` (so `Q ⧸ J` is module-finite over the
--   image: `finite_of_pow_idealOfVars_le`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L532-L542
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L532-L542

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.exists_linear_normalization [Infinite K] (J : Ideal (MvPolynomial (Fin n) K)) (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    ∃ y : Fin (quotDim J) → MvPolynomial (Fin n) K,
      (∀ i, (y i).IsHomogeneous 1) ∧
      Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
        MvPolynomial (Fin (quotDim J)) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J) ∧
      ∃ N : ℕ, idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y) := by sorry
