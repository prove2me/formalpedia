-- Prove2me | Theorems.hex_cd.hex_1a.Thm_Auto_aux_lMultiplier_truncation_decomp
-- name    : Auto.aux_lMultiplier_truncation_decomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:22:46.010287+00:00
-- url     : https://prove2.me/theorems/cd1aeadb-b61f-51e9-bb89-7ccc0e29dd0e
-- title:
--   Auto: aux l Multiplier truncation decomp
-- statement:
--   The Auto construction uses the aux l Multiplier truncation decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2575-L2585
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2575-L2585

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

theorem Auto.aux_lMultiplier_truncation_decomp {n : ℕ} (γ : GeometricParameters n) (N : ℕ)
    (hN : geometricDelta γ < N) :
    aux_multiplierIndexTruncation γ N =
      (aux_lMultiplierNegIndices N ∪ aux_lMultiplierVerticalIndices (geometricDelta γ)) ∪
        aux_lMultiplierPosIndices N := by sorry
