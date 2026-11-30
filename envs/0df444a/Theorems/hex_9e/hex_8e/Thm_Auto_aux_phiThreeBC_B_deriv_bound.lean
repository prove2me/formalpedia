-- Prove2me | Theorems.hex_9e.hex_8e.Thm_Auto_aux_phiThreeBC_B_deriv_bound
-- name    : Auto.aux_phiThreeBC.B_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:52.257312+00:00
-- url     : https://prove2.me/theorems/9e8ee026-9448-4bb6-ab5c-5ec71ad7de44
-- title:
--   aux phi Three BC: B deriv bound
-- statement:
--   The aux phi Three BC construction uses the B deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2428-L2457
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2428-L2457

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

theorem Auto.aux_phiThreeBC.B_deriv_bound (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m ≤ 3) (k : ℤ) (hk : -2 ≤ k) (x : ℝ) :
    ‖iteratedDeriv m (B b k) x‖ ≤ (4 : ℝ) ^ m * C_uniPair := by sorry
