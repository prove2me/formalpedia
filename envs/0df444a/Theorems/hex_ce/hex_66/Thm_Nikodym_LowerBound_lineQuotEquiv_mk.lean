-- Prove2me | Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
-- name    : Nikodym.LowerBound.lineQuotEquiv_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:15:23.809977+00:00
-- url     : https://prove2.me/theorems/ce662435-731f-4feb-b10e-f25ff25f7423
-- title:
--   Lower Bound: line Quot Equiv mk
-- statement:
--   Blueprint F04: `lineQuotEquiv` is induced by `res_{b,v}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L129-L131
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L129-L131

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}

theorem Nikodym.LowerBound.lineQuotEquiv_mk (b : Fin d → K) (hv : v ≠ 0) (f : MvPolynomial (Fin d) K) :
    lineQuotEquiv b hv (Ideal.Quotient.mk (lineIdeal b v) f) = lineRes b v f := by sorry

attribute [defeq] Nikodym.LowerBound.lineQuotEquiv_mk
