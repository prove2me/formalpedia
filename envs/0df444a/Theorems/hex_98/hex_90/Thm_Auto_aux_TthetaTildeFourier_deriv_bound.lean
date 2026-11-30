-- Prove2me | Theorems.hex_98.hex_90.Thm_Auto_aux_TthetaTildeFourier_deriv_bound
-- name    : Auto.aux_TthetaTildeFourier_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:39.842153+00:00
-- url     : https://prove2.me/theorems/9890b73c-5c3a-4d30-97bb-ecc43496f7e1
-- title:
--   Auto: aux Ttheta Tilde Fourier deriv bound
-- statement:
--   The Auto construction uses the aux Ttheta Tilde Fourier deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5246-L5303
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5246-L5303

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_TthetaTildeFourier_deriv_bound (b : windowBasedBumpFunctions)
    (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m (aux_TthetaTildeFourier b) xi‖ ≤
      (2 : ℝ) ^ 14 * C_uniPair := by sorry
