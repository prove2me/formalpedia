-- Prove2me | Theorems.hex_8d.hex_f0.Thm_Nikodym_LowerBound_mk_mem_restrictionSpace
-- name    : Nikodym.LowerBound.mk_mem_restrictionSpace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:49:35.705494+00:00
-- url     : https://prove2.me/theorems/8df061bb-76e9-5b62-b8fc-47638fc47a03
-- title:
--   Lower Bound: mk mem restriction Space
-- statement:
--   Blueprint F02: the class of an element of `P_{d,≤t}` lies in `V_I(t)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L67-L70
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L67-L70

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.mk_mem_restrictionSpace {f : MvPolynomial (Fin d) K}
    (hf : f ∈ restrictTotalDegree (Fin d) K t) :
    Ideal.Quotient.mk I f ∈ restrictionSpace I t := by sorry
