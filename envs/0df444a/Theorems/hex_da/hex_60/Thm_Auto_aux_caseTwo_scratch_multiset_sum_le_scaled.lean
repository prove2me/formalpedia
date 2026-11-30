-- Prove2me | Theorems.hex_da.hex_60.Thm_Auto_aux_caseTwo_scratch_multiset_sum_le_scaled
-- name    : Auto.aux_caseTwo.scratch_multiset_sum_le_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:14:17.292018+00:00
-- url     : https://prove2.me/theorems/da607b00-3124-4920-9977-8fbdf443b61d
-- title:
--   aux case Two: scratch multiset sum le scaled
-- statement:
--   The aux case Two construction uses the scratch multiset sum le scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9221-L9234
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9221-L9234

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo

theorem Auto.aux_caseTwo.scratch_multiset_sum_le_scaled {α : Type*} (P : Multiset α)
    (f g : α → ℝ) (D : ℝ) (h : ∀ q ∈ P, f q ≤ D * g q) :
    (P.map f).sum ≤ D * (P.map g).sum := by sorry
