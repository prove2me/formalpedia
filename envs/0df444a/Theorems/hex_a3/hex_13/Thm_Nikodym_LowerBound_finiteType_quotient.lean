-- Prove2me | Theorems.hex_a3.hex_13.Thm_Nikodym_LowerBound_finiteType_quotient
-- name    : Nikodym.LowerBound.finiteType_quotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:58.931632+00:00
-- url     : https://prove2.me/theorems/a313479f-45f1-4518-ad4a-c2cff6aad47b
-- title:
--   Lower Bound: finite Type quotient
-- statement:
--   Blueprint A01 (6): the quotient of a polynomial ring by an ideal is of finite type.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L328-L328
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L328-L328

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
omit [I.IsPrime]

theorem Nikodym.LowerBound.finiteType_quotient : Algebra.FiniteType K (MvPolynomial (Fin d) K ⧸ I) := by sorry
