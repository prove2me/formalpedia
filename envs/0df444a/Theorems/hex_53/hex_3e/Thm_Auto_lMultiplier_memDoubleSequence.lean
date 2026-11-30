-- Prove2me | Theorems.hex_53.hex_3e.Thm_Auto_lMultiplier_memDoubleSequence
-- name    : Auto.lMultiplier_memDoubleSequence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:15:58.722148+00:00
-- url     : https://prove2.me/theorems/533ee144-30ae-5a53-bb17-bceaec03cab0
-- title:
--   Auto: l Multiplier mem Double Sequence
-- statement:
--   The Auto construction uses the l Multiplier mem Double Sequence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2773-L2827
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2773-L2827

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

theorem Auto.lMultiplier_memDoubleSequence {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) : MemDoubleSequence γ.k (lMultiplier γ ι) := by sorry
