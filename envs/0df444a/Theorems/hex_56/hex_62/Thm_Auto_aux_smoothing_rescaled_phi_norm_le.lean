-- Prove2me | Theorems.hex_56.hex_62.Thm_Auto_aux_smoothing_rescaled_phi_norm_le
-- name    : Auto.aux_smoothing_rescaled_phi_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:19.614948+00:00
-- url     : https://prove2.me/theorems/566288e7-f79b-4219-b737-b6f48c0edbbf
-- title:
--   Auto: aux smoothing rescaled phi norm le
-- statement:
--   The Auto construction uses the aux smoothing rescaled phi norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1329-L1337
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1329-L1337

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

theorem Auto.aux_smoothing_rescaled_phi_norm_le
    (b : windowBasedBumpFunctions) (t x : ℝ) :
    ‖aux_realRescaled t (fun y ↦ b.phi0 y) x‖ ≤
      ‖t⁻¹‖ * SchwartzMap.seminorm ℝ 0 0 b.phi0 := by sorry
