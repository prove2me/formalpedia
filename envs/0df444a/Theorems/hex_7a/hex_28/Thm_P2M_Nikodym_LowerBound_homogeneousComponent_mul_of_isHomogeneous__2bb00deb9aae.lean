-- Prove2me | Theorems.hex_7a.hex_28.Thm_P2M_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous__2bb00deb9aae
-- name    : P2M_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous__2bb00deb9aae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:27.979084+00:00
-- url     : https://prove2.me/theorems/7a28647a-d4ba-56ab-aadc-f4749e4cda74
-- title:
--   P2 M Nikodym Lower Bound homogeneous Component mul of is Homogeneous  2bb00deb9aae: P2 M Nikodym Lower Bound homogeneous Component mul of is Homogeneous  2bb00deb9aae
-- statement:
--   Blueprint A02/B01 (risk 3): the degree-`(n + m)` component of `G * F`, for a form `F` of
--   degree `m`, is `(G)_n * F`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L169-L172
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L169-L172

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem P2M_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous__2bb00deb9aae {F : MvPolynomial σ K} {m : ℕ}
    (hF : F.IsHomogeneous m) (n : ℕ) (G : MvPolynomial σ K) :
    homogeneousComponent (n + m) (G * F) = homogeneousComponent n G * F := by sorry

alias «Nikodym».«LowerBound».«homogeneousComponent_mul_of_isHomogeneous'» := P2M_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous__2bb00deb9aae
