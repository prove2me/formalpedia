-- Prove2me | Theorems.hex_62.hex_4e.Thm_Auto_aux_caseThree_scratch_caseThree_integrable_multiset_sum
-- name    : Auto.aux_caseThree.scratch_caseThree_integrable_multiset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:25:20.955836+00:00
-- url     : https://prove2.me/theorems/624e334f-c827-5548-9f56-2e3a433eae81
-- title:
--   aux case Three: scratch case Three integrable multiset sum
-- statement:
--   The aux case Three construction uses the scratch case Three integrable multiset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12474-L12485
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12474-L12485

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
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_integrable_multiset_sum {α : Type*} (P : Multiset α)
    (g : α → ℝ → ℝ) (hg : ∀ q ∈ P, Integrable (g q)) :
    Integrable (fun x : ℝ => (P.map fun q => g q x).sum) := by sorry
