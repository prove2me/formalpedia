-- Prove2me | Theorems.hex_bd.hex_ac.Thm_Auto_aux_phiThreeProduct_triple_profile_bound
-- name    : Auto.aux_phiThreeProduct.triple_profile_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:16.309392+00:00
-- url     : https://prove2.me/theorems/bdac43d2-4a13-4cb5-b1ce-0226952d2f84
-- title:
--   aux phi Three Product: triple profile bound
-- statement:
--   The aux phi Three Product construction uses the triple profile bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2699-L2909
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2699-L2909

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
open Auto.aux_phiThreeProduct
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal

theorem Auto.aux_phiThreeProduct.triple_profile_bound (c : ℝ) (hc : 1 ≤ c)
    (A B C : ℝ → ℂ) (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B)
    (hC : ContDiff ℝ 3 C) (x : ℝ)
    (hA0 : ‖iteratedDeriv 0 A x‖ ≤ 4)
    (hA1 : ‖iteratedDeriv 1 A x‖ ≤ 4)
    (hA2 : ‖iteratedDeriv 2 A x‖ ≤ 86)
    (hA3 : ‖iteratedDeriv 3 A x‖ ≤ 2048)
    (hB0 : ‖iteratedDeriv 0 B x‖ ≤ 1)
    (hB1 : ‖iteratedDeriv 1 B x‖ ≤ 4 * c)
    (hB2 : ‖iteratedDeriv 2 B x‖ ≤ 16 * c)
    (hB3 : ‖iteratedDeriv 3 B x‖ ≤ 64 * c)
    (hC0 : ‖iteratedDeriv 0 C x‖ ≤ 1)
    (hC1 : ‖iteratedDeriv 1 C x‖ ≤ 3 * c)
    (hC2 : ‖iteratedDeriv 2 C x‖ ≤ 5 * c)
    (hC3 : ‖iteratedDeriv 3 C x‖ ≤ 9 * c) :
    ∀ m : ℕ, m < 4 → ‖iteratedDeriv m (A * B * C) x‖ ≤ D c m := by sorry
