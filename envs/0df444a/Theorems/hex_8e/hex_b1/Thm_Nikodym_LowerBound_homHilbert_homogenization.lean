-- Prove2me | Theorems.hex_8e.hex_b1.Thm_Nikodym_LowerBound_homHilbert_homogenization
-- name    : Nikodym.LowerBound.homHilbert_homogenization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:38:42.090687+00:00
-- url     : https://prove2.me/theorems/8eb1c163-d090-5601-b4f7-2f3d0baa883a
-- title:
--   Lower Bound: hom Hilbert homogenization
-- statement:
--   Blueprint A05: **the homogeneous Hilbert function of `Iʰ` is the affine Hilbert function of
--   `I`**: `homHilbert (homogenization I) t = hilbert I t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L338-L349
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L338-L349

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))

theorem Nikodym.LowerBound.homHilbert_homogenization (t : ℕ) : homHilbert (homogenization I) t = hilbert I t := by sorry
