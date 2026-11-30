-- Prove2me | Theorems.hex_6b.hex_bc.Thm_Nikodym_LowerBound_finrank_homogeneousSubmodule_succ
-- name    : Nikodym.LowerBound.finrank_homogeneousSubmodule_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:09:53.903784+00:00
-- url     : https://prove2.me/theorems/6bbcd9a8-e57c-5f06-975f-c4da6f393173
-- title:
--   Lower Bound: finrank homogeneous Submodule succ
-- statement:
--   Node A08 (lower bound): `dim_K S_j = (j + k).choose k` for `S = MvPolynomial (Fin (k + 1)) K`
--   (via `dehomEquiv j : S_j ≃ P_{≤ j}`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L256-L258
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L256-L258

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}

theorem Nikodym.LowerBound.finrank_homogeneousSubmodule_succ (j : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (k + 1)) K j) = (j + k).choose k := by sorry
