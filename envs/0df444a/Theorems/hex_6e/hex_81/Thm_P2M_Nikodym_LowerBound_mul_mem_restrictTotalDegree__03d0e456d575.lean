-- Prove2me | Theorems.hex_6e.hex_81.Thm_P2M_Nikodym_LowerBound_mul_mem_restrictTotalDegree__03d0e456d575
-- name    : P2M_Nikodym_LowerBound_mul_mem_restrictTotalDegree__03d0e456d575
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:44:12.577544+00:00
-- url     : https://prove2.me/theorems/6e816027-039d-5618-ad8a-de18090bae70
-- title:
--   P2 M Nikodym Lower Bound mul mem restrict Total Degree  03d0e456d575: P2 M Nikodym Lower Bound mul mem restrict Total Degree  03d0e456d575
-- statement:
--   Blueprint F01: multiplication by a polynomial of degree at most `e` maps `P_{d,≤t}` into
--   `P_{d,≤t+e}` (right multiplication version).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L136-L140
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L136-L140

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem P2M_Nikodym_LowerBound_mul_mem_restrictTotalDegree__03d0e456d575 {t e : ℕ} {f g : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) (hg : g.totalDegree ≤ e) :
    f * g ∈ restrictTotalDegree (Fin d) K (t + e) := by sorry

alias «Nikodym».«LowerBound».«mul_mem_restrictTotalDegree'» := P2M_Nikodym_LowerBound_mul_mem_restrictTotalDegree__03d0e456d575
