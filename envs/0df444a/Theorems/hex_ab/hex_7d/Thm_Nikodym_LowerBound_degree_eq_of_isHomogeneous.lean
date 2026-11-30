-- Prove2me | Theorems.hex_ab.hex_7d.Thm_Nikodym_LowerBound_degree_eq_of_isHomogeneous
-- name    : Nikodym.LowerBound.degree_eq_of_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:33:48.401016+00:00
-- url     : https://prove2.me/theorems/ab7dd915-7164-55f8-8280-b91b53c8ff35
-- title:
--   Lower Bound: degree eq of is Homogeneous
-- statement:
--   Blueprint A05: every exponent in the support of a form of degree `t` has degree `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L175-L178
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L175-L178

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.degree_eq_of_isHomogeneous {F : MvPolynomial σ K} {t : ℕ} (hF : F.IsHomogeneous t)
    {d : σ →₀ ℕ} (hd : d ∈ F.support) : d.degree = t := by sorry
