-- Prove2me | Theorems.hex_c5.hex_8d.Thm_Auto_aux_multiplierIndexPartialSum_memW0
-- name    : Auto.aux_multiplierIndexPartialSum_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:56:17.473547+00:00
-- url     : https://prove2.me/theorems/c58d8eae-0d4d-5e1a-91a9-778cdeb8862f
-- title:
--   Auto: aux multiplier Index Partial Sum mem W0
-- statement:
--   The Auto construction uses the aux multiplier Index Partial Sum mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2870-L2886
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2870-L2886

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

theorem Auto.aux_multiplierIndexPartialSum_memW0 {n : ℕ} (γ : GeometricParameters n)
    (Xι : MultiplierIndex γ → DoubleSequence γ.k)
    (hXι : ∀ ι, MemDoubleSequence γ.k (Xι ι))
    (i : Fin γ.k) (j : ℤ) (N : ℕ) :
    MemW0 (multiplierIndexPartialSum γ Xι i j N) := by sorry
