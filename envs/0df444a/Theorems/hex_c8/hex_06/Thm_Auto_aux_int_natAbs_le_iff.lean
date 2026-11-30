-- Prove2me | Theorems.hex_c8.hex_06.Thm_Auto_aux_int_natAbs_le_iff
-- name    : Auto.aux_int_natAbs_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:15:48.389522+00:00
-- url     : https://prove2.me/theorems/c8066120-17d5-502c-bf3b-f8077c4ab255
-- title:
--   Auto: aux int nat Abs le iff
-- statement:
--   The Auto construction uses the aux int nat Abs le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2570-L2573
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2570-L2573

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

theorem Auto.aux_int_natAbs_le_iff (z : ℤ) (N : ℕ) :
    z.natAbs ≤ N ↔ (-(N : ℤ) ≤ z ∧ z ≤ N) := by sorry
