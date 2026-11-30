-- Prove2me | Theorems.hex_c4.hex_80.Thm_Auto_aux_integrable_lMultiplierAtScale_integrand
-- name    : Auto.aux_integrable_lMultiplierAtScale_integrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:49:11.508627+00:00
-- url     : https://prove2.me/theorems/c48099cf-d312-47cc-b4d0-dea100eb6742
-- title:
--   Auto: aux integrable l Multiplier At Scale integrand
-- statement:
--   The Auto construction uses the aux integrable l Multiplier At Scale integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2411-L2424
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2411-L2424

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

theorem Auto.aux_integrable_lMultiplierAtScale_integrand
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ => hMultiplier γ i j (v.1 - p, v.2 - p) *
      standardBumpRescale t p) := by sorry
