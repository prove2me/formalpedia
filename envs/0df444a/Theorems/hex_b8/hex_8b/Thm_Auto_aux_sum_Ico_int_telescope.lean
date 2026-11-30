-- Prove2me | Theorems.hex_b8.hex_8b.Thm_Auto_aux_sum_Ico_int_telescope
-- name    : Auto.aux_sum_Ico_int_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:57:08.917286+00:00
-- url     : https://prove2.me/theorems/b88b0968-8684-574e-9c05-afa6b8e337a7
-- title:
--   Auto: aux sum Ico int telescope
-- statement:
--   The Auto construction uses the aux sum Ico int telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2587-L2598
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2587-L2598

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

theorem Auto.aux_sum_Ico_int_telescope {A : Type*} [AddCommGroup A] (f : ℤ → A)
    (a : ℤ) (N : ℕ) :
    (∑ r ∈ Finset.Ico a (a + (N : ℤ)), (f r - f (r + 1))) =
      f a - f (a + (N : ℤ)) := by sorry
