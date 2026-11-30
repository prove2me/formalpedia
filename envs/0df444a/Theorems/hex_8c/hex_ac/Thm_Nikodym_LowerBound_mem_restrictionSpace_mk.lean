-- Prove2me | Theorems.hex_8c.hex_ac.Thm_Nikodym_LowerBound_mem_restrictionSpace_mk
-- name    : Nikodym.LowerBound.mem_restrictionSpace_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:31.893797+00:00
-- url     : https://prove2.me/theorems/8cac7e63-caa3-521b-8c09-4e99e4a0e6f6
-- title:
--   Lower Bound: mem restriction Space mk
-- statement:
--   Blueprint F02: the class of a polynomial of total degree at most `t` lies in `V_I(t)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L62-L64
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L62-L64

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.mem_restrictionSpace_mk {f : MvPolynomial (Fin d) K} (hf : f.totalDegree ≤ t) :
    Ideal.Quotient.mk I f ∈ restrictionSpace I t := by sorry
