-- Prove2me | Theorems.hex_5e.hex_f3.Thm_Auto_aux_reduction_hzero_orthogonal_dichotomy_zero
-- name    : Auto.aux_reduction_hzero_orthogonal_dichotomy_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:37.617587+00:00
-- url     : https://prove2.me/theorems/5ef34743-968f-5284-9703-e52fdc39220b
-- title:
--   Auto: aux reduction hzero orthogonal dichotomy zero
-- statement:
--   The coordinate dichotomy used to split the first mixed height-zero term.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3317-L3344
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3317-L3344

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

theorem Auto.aux_reduction_hzero_orthogonal_dichotomy_zero (w0 w1 : ℝ) :
    |w0 + w1| ≤ (2 * Real.sqrt 2) * |Real.sqrt 2 * w1| ∨
      |Real.sqrt 2 * w0| ≤ (2 * Real.sqrt 2) * |w0 - w1| := by sorry
