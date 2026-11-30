-- Prove2me | Theorems.hex_c2.hex_5e.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff_forall_support
-- name    : Nikodym.LowerBound.mem_restrictTotalDegree_iff_forall_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:42.999001+00:00
-- url     : https://prove2.me/theorems/c25edc13-6c51-5f5f-a629-f0818e0f4fdb
-- title:
--   Lower Bound: mem restrict Total Degree iff forall support
-- statement:
--   Blueprint F01: `f ∈ P_{d,≤t}` iff every exponent vector in the support of `f` has degree
--   at most `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L92-L95
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L92-L95

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.mem_restrictTotalDegree_iff_forall_support {t : ℕ} {f : MvPolynomial (Fin d) K} :
    f ∈ restrictTotalDegree (Fin d) K t ↔ ∀ α ∈ f.support, α.degree ≤ t := by sorry
