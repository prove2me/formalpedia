-- Prove2me | Theorems.hex_90.hex_d3.Thm_Auto_aux_phiThreeBC_F_deriv_bound
-- name    : Auto.aux_phiThreeBC.F_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:03:43.051564+00:00
-- url     : https://prove2.me/theorems/90d3d9d1-d108-51bb-9312-a3a6e07b09f9
-- title:
--   aux phi Three BC: F deriv bound
-- statement:
--   The aux phi Three BC construction uses the F deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2394-L2411
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2394-L2411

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

theorem Auto.aux_phiThreeBC.F_deriv_bound (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m ≤ 3) (x : ℝ) : ‖iteratedDeriv m (F b) x‖ ≤ C_uniPair := by sorry
