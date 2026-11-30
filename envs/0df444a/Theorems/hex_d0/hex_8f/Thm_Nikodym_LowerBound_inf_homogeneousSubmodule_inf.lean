-- Prove2me | Theorems.hex_d0.hex_8f.Thm_Nikodym_LowerBound_inf_homogeneousSubmodule_inf
-- name    : Nikodym.LowerBound.inf_homogeneousSubmodule_inf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:15:34.434656+00:00
-- url     : https://prove2.me/theorems/d08fff83-1915-4e23-af0c-dd3bdf0f0bd4
-- title:
--   Lower Bound: inf homogeneous Submodule inf
-- statement:
--   Blueprint B02(i): the degree-`t` piece of `A ⊓ B` (no homogeneity needed).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L189-L195
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L189-L195

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A B : Ideal (MvPolynomial σ K)}

theorem Nikodym.LowerBound.inf_homogeneousSubmodule_inf (A B : Ideal (MvPolynomial σ K)) (t : ℕ) :
    (A ⊓ B).restrictScalars K ⊓ homogeneousSubmodule σ K t =
      (A.restrictScalars K ⊓ homogeneousSubmodule σ K t) ⊓
        (B.restrictScalars K ⊓ homogeneousSubmodule σ K t) := by sorry
