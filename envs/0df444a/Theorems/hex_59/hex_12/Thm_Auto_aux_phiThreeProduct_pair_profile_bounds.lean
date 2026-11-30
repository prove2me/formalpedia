-- Prove2me | Theorems.hex_59.hex_12.Thm_Auto_aux_phiThreeProduct_pair_profile_bounds
-- name    : Auto.aux_phiThreeProduct.pair_profile_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:04:08.158182+00:00
-- url     : https://prove2.me/theorems/5912f214-eb8c-4c1b-ba67-e982537c851d
-- title:
--   aux phi Three Product: pair profile bounds
-- statement:
--   The aux phi Three Product construction uses the pair profile bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2613-L2697
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2613-L2697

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

theorem Auto.aux_phiThreeProduct.pair_profile_bounds (c : ℝ) (A B : ℝ → ℂ)
    (hA : ContDiff ℝ 3 A) (hB : ContDiff ℝ 3 B) (x : ℝ)
    (hA0 : ‖iteratedDeriv 0 A x‖ ≤ 4)
    (hA1 : ‖iteratedDeriv 1 A x‖ ≤ 4)
    (hA2 : ‖iteratedDeriv 2 A x‖ ≤ 86)
    (hA3 : ‖iteratedDeriv 3 A x‖ ≤ 2048)
    (hB0 : ‖iteratedDeriv 0 B x‖ ≤ 1)
    (hB1 : ‖iteratedDeriv 1 B x‖ ≤ 4 * c)
    (hB2 : ‖iteratedDeriv 2 B x‖ ≤ 16 * c)
    (hB3 : ‖iteratedDeriv 3 B x‖ ≤ 64 * c) :
    ‖iteratedDeriv 0 (A * B) x‖ ≤ 4 ∧
      ‖iteratedDeriv 1 (A * B) x‖ ≤ 4 + 16*c ∧
      ‖iteratedDeriv 2 (A * B) x‖ ≤ 96*c + 86 ∧
      ‖iteratedDeriv 3 (A * B) x‖ ≤ 1480*c + 2048 := by sorry
