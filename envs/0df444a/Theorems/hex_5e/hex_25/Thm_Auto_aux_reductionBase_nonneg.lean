-- Prove2me | Theorems.hex_5e.hex_25.Thm_Auto_aux_reductionBase_nonneg
-- name    : Auto.aux_reductionBase_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:59.021264+00:00
-- url     : https://prove2.me/theorems/5e25a289-e2fa-5c95-8c1c-bf1f4784cc97
-- title:
--   Auto: aux reduction Base nonneg
-- statement:
--   Nonnegativity of the absolute reduction base kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6109-L6112
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6109-L6112

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reductionBase_nonneg (n : ℕ) (D : ReductionData) (h : ℕ) (j : ℤ)
    (x : RealVector 1 × RealVector 1) :
    0 ≤ aux_reductionBase n D h j x := by sorry
