-- Prove2me | Theorems.hex_b5.hex_15.Thm_Auto_aux_phiThreeBC_C_deriv_bound
-- name    : Auto.aux_phiThreeBC.C_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:28.16513+00:00
-- url     : https://prove2.me/theorems/b5152531-8d3c-4ba2-b15d-8aba7090d7d8
-- title:
--   aux phi Three BC: C deriv bound
-- statement:
--   The aux phi Three BC construction uses the C deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2571-L2593
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2571-L2593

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

theorem Auto.aux_phiThreeBC.C_deriv_bound (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m ≤ 3) (x : ℝ) :
    ‖iteratedDeriv m (C b) x‖ ≤ (1 + (2:ℝ)^m) * C_uniPair := by sorry
