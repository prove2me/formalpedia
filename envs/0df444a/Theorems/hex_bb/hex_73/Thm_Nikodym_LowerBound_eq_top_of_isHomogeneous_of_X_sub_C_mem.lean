-- Prove2me | Theorems.hex_bb.hex_73.Thm_Nikodym_LowerBound_eq_top_of_isHomogeneous_of_X_sub_C_mem
-- name    : Nikodym.LowerBound.eq_top_of_isHomogeneous_of_X_sub_C_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:32.415161+00:00
-- url     : https://prove2.me/theorems/bb731b68-9a1e-5da1-982a-eeabbd57cac9
-- title:
--   Lower Bound: eq top of is Homogeneous of X sub C mem
-- statement:
--   Blueprint A05: a homogeneous ideal containing `X i - C c` with `c ≠ 0` is the unit ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L274-L279
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L274-L279

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.eq_top_of_isHomogeneous_of_X_sub_C_mem {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) {i : σ} {c : K} (hc : c ≠ 0)
    (h : X i - C c ∈ J) : J = ⊤ := by sorry
