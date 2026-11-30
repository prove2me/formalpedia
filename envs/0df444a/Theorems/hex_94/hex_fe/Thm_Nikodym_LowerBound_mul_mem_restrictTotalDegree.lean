-- Prove2me | Theorems.hex_94.hex_fe.Thm_Nikodym_LowerBound_mul_mem_restrictTotalDegree
-- name    : Nikodym.LowerBound.mul_mem_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:05.040724+00:00
-- url     : https://prove2.me/theorems/94fe29a0-40b3-592b-8502-e66d49cff464
-- title:
--   Lower Bound: mul mem restrict Total Degree
-- statement:
--   Blueprint F01: multiplication by a polynomial of degree at most `e` maps `P_{d,≤t}` into
--   `P_{d,≤t+e}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L127-L132
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L127-L132

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.mul_mem_restrictTotalDegree {t e : ℕ} {f g : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) (hg : g.totalDegree ≤ e) :
    g * f ∈ restrictTotalDegree (Fin d) K (t + e) := by sorry
