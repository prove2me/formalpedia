-- Prove2me | Theorems.hex_bf.hex_5a.Thm_Auto_thetaTildeFourier_deriv_bound
-- name    : Auto.thetaTildeFourier_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:17:19.754888+00:00
-- url     : https://prove2.me/theorems/bf5ae996-4776-5b79-a518-9cb622727dac
-- title:
--   Auto: theta Tilde Fourier deriv bound
-- statement:
--   Global Fourier derivative bounds for the primitive thetaTilde.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5185-L5191
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L5185-L5191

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

theorem Auto.thetaTildeFourier_deriv_bound (b : windowBasedBumpFunctions)
    (m : ℕ) (hm : m ≤ 3) (xi : ℝ) :
    ‖iteratedDeriv m (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) xi‖ ≤
      (2 : ℝ) ^ 14 * C_uniPair := by sorry
