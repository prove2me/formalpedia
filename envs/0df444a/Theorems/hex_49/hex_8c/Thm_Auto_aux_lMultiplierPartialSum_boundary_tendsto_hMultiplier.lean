-- Prove2me | Theorems.hex_49.hex_8c.Thm_Auto_aux_lMultiplierPartialSum_boundary_tendsto_hMultiplier
-- name    : Auto.aux_lMultiplierPartialSum_boundary_tendsto_hMultiplier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:51:02.561978+00:00
-- url     : https://prove2.me/theorems/498cd884-af7c-5ccd-8a63-2fa076c60dc9
-- title:
--   Auto: aux l Multiplier Partial Sum boundary tendsto h Multiplier
-- statement:
--   The Auto construction uses the aux l Multiplier Partial Sum boundary tendsto h Multiplier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2485-L2559
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2485-L2559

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

theorem Auto.aux_lMultiplierPartialSum_boundary_tendsto_hMultiplier
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun N : ℕ => eLpNorm
      ((lMultiplierAtScale γ
          ((2 : ℝ) ^ (-(N : ℤ)) *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
        lMultiplierAtScale γ
          ((2 : ℝ) ^ (N : ℤ) *
            γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j) -
        hMultiplier γ i j) 1 volume) atTop (nhds 0) := by sorry
