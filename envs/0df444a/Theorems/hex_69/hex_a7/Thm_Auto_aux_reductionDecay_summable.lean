-- Prove2me | Theorems.hex_69.hex_a7.Thm_Auto_aux_reductionDecay_summable
-- name    : Auto.aux_reductionDecay_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:52:46.407783+00:00
-- url     : https://prove2.me/theorems/69a790c9-01e9-5434-a9e8-69278c648c01
-- title:
--   Auto: aux reduction Decay summable
-- statement:
--   Summability of the polynomially weighted Gaussian expansion used for the
--   finite-prefix estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6859-L6886
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6859-L6886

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

theorem Auto.aux_reductionDecay_summable (h : ℕ) {q : ℝ} (_hq0 : 0 ≤ q) (hq : q ≤ 2) :
    Summable (fun m : Fin 2 → ℕ => gaussianExpansionWeight m *
      Real.rpow ((h : ℝ) + 1 + (m 0 : ℝ) + (m 1 : ℝ)) q) := by sorry
