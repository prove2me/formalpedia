-- Prove2me | Theorems.hex_8f.hex_d8.Thm_Nikodym_LowerBound_isDomain_quotient
-- name    : Nikodym.LowerBound.isDomain_quotient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:19:38.401959+00:00
-- url     : https://prove2.me/theorems/8fd89f7c-928a-54d0-a0d6-1f49d74f7e33
-- title:
--   Lower Bound: is Domain quotient
-- statement:
--   Blueprint A01 (6): the quotient of a polynomial ring by a prime is a domain.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L324-L324
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L324-L324

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]

theorem Nikodym.LowerBound.isDomain_quotient : IsDomain (MvPolynomial (Fin d) K ⧸ I) := by sorry
