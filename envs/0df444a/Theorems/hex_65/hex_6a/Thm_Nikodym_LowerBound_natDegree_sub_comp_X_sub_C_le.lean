-- Prove2me | Theorems.hex_65.hex_6a.Thm_Nikodym_LowerBound_natDegree_sub_comp_X_sub_C_le
-- name    : Nikodym.LowerBound.natDegree_sub_comp_X_sub_C_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:00:20.686961+00:00
-- url     : https://prove2.me/theorems/656a2da8-3957-599f-b1ee-1ab95a8e5c6b
-- title:
--   Lower Bound: nat Degree sub comp X sub C le
-- statement:
--   Blueprint B02(v): for `natDegree p ≤ n + 1`, the difference `p - p.comp (X - C e)` has
--   `natDegree ≤ n` (the top coefficients cancel).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L274-L280
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L274-L280

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}

theorem Nikodym.LowerBound.natDegree_sub_comp_X_sub_C_le {p : Polynomial ℚ} {n : ℕ} (hp : p.natDegree ≤ n + 1)
    (e : ℚ) : (p - p.comp (Polynomial.X - Polynomial.C e)).natDegree ≤ n := by sorry
