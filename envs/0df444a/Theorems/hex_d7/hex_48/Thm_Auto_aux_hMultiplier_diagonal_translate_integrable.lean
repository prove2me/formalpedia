-- Prove2me | Theorems.hex_d7.hex_48.Thm_Auto_aux_hMultiplier_diagonal_translate_integrable
-- name    : Auto.aux_hMultiplier_diagonal_translate_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:53:12.614065+00:00
-- url     : https://prove2.me/theorems/d7488107-e42d-52b7-8045-83329831e685
-- title:
--   Auto: aux h Multiplier diagonal translate integrable
-- statement:
--   The Auto construction uses the aux h Multiplier diagonal translate integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2386-L2409
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2386-L2409

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_hMultiplier_diagonal_translate_integrable
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    Integrable (fun p : ℝ => hMultiplier γ i j (v.1 - p, v.2 - p)) := by sorry
