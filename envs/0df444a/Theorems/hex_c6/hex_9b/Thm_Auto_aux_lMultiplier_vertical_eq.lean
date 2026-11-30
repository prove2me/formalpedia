-- Prove2me | Theorems.hex_c6.hex_9b.Thm_Auto_aux_lMultiplier_vertical_eq
-- name    : Auto.aux_lMultiplier_vertical_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:49:22.420132+00:00
-- url     : https://prove2.me/theorems/c69bf8c7-5319-5d86-8485-668102b0394c
-- title:
--   Auto: aux l Multiplier vertical eq
-- statement:
--   The Auto construction uses the aux l Multiplier vertical eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2441-L2451
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2441-L2451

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

theorem Auto.aux_lMultiplier_vertical_eq
    {n : ℕ} (γ : GeometricParameters n) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 = 0) :
    lMultiplier γ ι i j =
      lMultiplierAtScale γ (γ.scales i 1 (j + ι.1.2 - 1)) i j -
        lMultiplierAtScale γ (γ.scales i 1 (j + ι.1.2)) i j := by sorry
