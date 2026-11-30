-- Prove2me | Theorems.hex_55.hex_3f.Thm_SumsDifferences_ConverseAmplification_le_rpow_mul_of_le_of_le_rpow
-- name    : SumsDifferences.ConverseAmplification.le_rpow_mul_of_le_of_le_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:23.086896+00:00
-- url     : https://prove2.me/theorems/553fbeca-4a4c-50b9-809e-b404dc17b47c
-- title:
--   Converse Amplification: le rpow mul of le of le rpow
-- statement:
--   `x ≤ U` and `x ≤ v^λ` give `x ≤ U^{1−1/λ} v` (for `λ ≥ 1`).
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaLocalization.lean#L117-L130
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaLocalization.lean#L117-L130

module
public import Mathlib
public import Definitions.hex_82.hex_3b.Def_SumDifference_ThetaDefs
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.ConverseAmplification
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

theorem SumsDifferences.ConverseAmplification.le_rpow_mul_of_le_of_le_rpow {x U v lam : ℝ} (hx : 0 ≤ x) (hlam : 1 ≤ lam)
    (hU : x ≤ U) (hv0 : 0 ≤ v) (hv : x ≤ v ^ lam) : x ≤ U ^ (1 - 1 / lam) * v := by sorry
