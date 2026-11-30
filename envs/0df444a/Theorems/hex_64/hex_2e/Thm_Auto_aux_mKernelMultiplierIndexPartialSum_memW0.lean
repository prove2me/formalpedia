-- Prove2me | Theorems.hex_64.hex_2e.Thm_Auto_aux_mKernelMultiplierIndexPartialSum_memW0
-- name    : Auto.aux_mKernelMultiplierIndexPartialSum_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:26:45.430295+00:00
-- url     : https://prove2.me/theorems/642eeffc-450a-519b-bb75-bf5608f7e550
-- title:
--   Auto: aux m Kernel Multiplier Index Partial Sum mem W0
-- statement:
--   The Auto construction uses the aux m Kernel Multiplier Index Partial Sum mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2989-L3006
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2989-L3006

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

theorem Auto.aux_mKernelMultiplierIndexPartialSum_memW0 {n : ℕ}
    (γ : GeometricParameters n)
    (Mι : MultiplierIndex γ → Auto.MKernel γ.k)
    (hMι : ∀ ι, MemW0 (Mι ι)) (N : ℕ) :
    MemW0 (mKernelMultiplierIndexPartialSum γ Mι N) := by sorry
