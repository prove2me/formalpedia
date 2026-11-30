-- Prove2me | Theorems.hex_51.hex_45.Thm_Nikodym_LowerBound_X_zero_notMem_homogenization
-- name    : Nikodym.LowerBound.X_zero_notMem_homogenization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:25:01.906158+00:00
-- url     : https://prove2.me/theorems/51452b63-06e0-508f-a203-82706e84d927
-- title:
--   Lower Bound: X zero not Mem homogenization
-- statement:
--   Blueprint A05: `X₀ ∉ Iʰ` for a proper ideal `I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L301-L303
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L301-L303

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
variable {I}
variable (I)

theorem Nikodym.LowerBound.X_zero_notMem_homogenization (hI : I ≠ ⊤) : X 0 ∉ homogenization I := by sorry
