-- Prove2me | Theorems.hex_9d.hex_9b.Thm_Auto_aux_lMultiplierPartialSum_eq_boundary
-- name    : Auto.aux_lMultiplierPartialSum_eq_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:54:51.233289+00:00
-- url     : https://prove2.me/theorems/9d9b669c-8a52-5bb1-a5c4-d0c942e920f0
-- title:
--   Auto: aux l Multiplier Partial Sum eq boundary
-- statement:
--   The Auto construction uses the aux l Multiplier Partial Sum eq boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2743-L2771
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2743-L2771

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

theorem Auto.aux_lMultiplierPartialSum_eq_boundary {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (N : ℕ) (hN : geometricDelta γ < N) :
    lMultiplierPartialSum γ i j N =
      lMultiplierAtScale γ ((2 : ℝ) ^ (-(N : ℤ)) *
        γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
      lMultiplierAtScale γ ((2 : ℝ) ^ (N : ℤ) *
        γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j := by sorry
