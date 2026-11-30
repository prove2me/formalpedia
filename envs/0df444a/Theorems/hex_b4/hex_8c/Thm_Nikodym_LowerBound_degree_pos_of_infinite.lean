-- Prove2me | Theorems.hex_b4.hex_8c.Thm_Nikodym_LowerBound_degree_pos_of_infinite
-- name    : Nikodym.LowerBound.degree_pos_of_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:19:43.901246+00:00
-- url     : https://prove2.me/theorems/b48cd61e-4228-5524-9471-d14560c0c30d
-- title:
--   Lower Bound: degree pos of infinite
-- statement:
--   Blueprint A04′ over an infinite field: a prime has positive degree.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L70-L74
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L70-L74

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
variable [Infinite K]

theorem Nikodym.LowerBound.degree_pos_of_infinite (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    0 < degree I := by sorry
