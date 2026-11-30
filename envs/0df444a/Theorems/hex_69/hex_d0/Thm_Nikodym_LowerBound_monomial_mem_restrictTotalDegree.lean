-- Prove2me | Theorems.hex_69.hex_d0.Thm_Nikodym_LowerBound_monomial_mem_restrictTotalDegree
-- name    : Nikodym.LowerBound.monomial_mem_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:40.395655+00:00
-- url     : https://prove2.me/theorems/69d08afa-d6ea-570a-a0fe-3f12c185494e
-- title:
--   Lower Bound: monomial mem restrict Total Degree
-- statement:
--   Blueprint F01: a monomial with exponent vector of degree at most `t` lies in `P_{d,≤t}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L160-L163
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L160-L163

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.monomial_mem_restrictTotalDegree {t : ℕ} {α : Fin d →₀ ℕ} (hα : α.degree ≤ t) (a : K) :
    (monomial α a : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t := by sorry
