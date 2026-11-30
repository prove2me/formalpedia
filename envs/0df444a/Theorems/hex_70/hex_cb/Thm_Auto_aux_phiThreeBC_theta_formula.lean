-- Prove2me | Theorems.hex_70.hex_cb.Thm_Auto_aux_phiThreeBC_theta_formula
-- name    : Auto.aux_phiThreeBC.theta_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:52.939458+00:00
-- url     : https://prove2.me/theorems/70cbd1f3-a5e2-5a79-b5ba-4b18673c38df
-- title:
--   aux phi Three BC: theta formula
-- statement:
--   The aux phi Three BC construction uses the theta formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2533-L2541
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2533-L2541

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
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeBC.theta_formula (b : windowBasedBumpFunctions) (xi : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ (windowBasedBumpFunctions.theta b x : ℂ)) xi =
      F b xi - F b (2 * xi) := by sorry
