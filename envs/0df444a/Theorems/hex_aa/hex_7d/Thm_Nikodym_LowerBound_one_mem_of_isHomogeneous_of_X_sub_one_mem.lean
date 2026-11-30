-- Prove2me | Theorems.hex_aa.hex_7d.Thm_Nikodym_LowerBound_one_mem_of_isHomogeneous_of_X_sub_one_mem
-- name    : Nikodym.LowerBound.one_mem_of_isHomogeneous_of_X_sub_one_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:09.192182+00:00
-- url     : https://prove2.me/theorems/aa7dee7c-9c86-517d-93af-3ad695873734
-- title:
--   Lower Bound: one mem of is Homogeneous of X sub one mem
-- statement:
--   Blueprint A05: a homogeneous ideal containing `X i - 1` contains `1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L282-L287
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L282-L287

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.one_mem_of_isHomogeneous_of_X_sub_one_mem {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) {i : σ} (h : X i - 1 ∈ J) :
    (1 : MvPolynomial σ K) ∈ J := by sorry
