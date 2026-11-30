-- Prove2me | Theorems.hex_92.hex_0c.Thm_Nikodym_LowerBound_restrictTotalDegree_eq_restrictSupport
-- name    : Nikodym.LowerBound.restrictTotalDegree_eq_restrictSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:00.938349+00:00
-- url     : https://prove2.me/theorems/920c55f3-b670-5933-a6e1-e19741983c53
-- title:
--   Lower Bound: restrict Total Degree eq restrict Support
-- statement:
--   Blueprint F01: `P_{d,≤t}` is the span of the monomials with exponents in `exponentsLE d t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L98-L105
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L98-L105

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.restrictTotalDegree_eq_restrictSupport (t : ℕ) :
    restrictTotalDegree (Fin d) K t =
      restrictSupport K (↑(exponentsLE d t) : Set (Fin d →₀ ℕ)) := by sorry
