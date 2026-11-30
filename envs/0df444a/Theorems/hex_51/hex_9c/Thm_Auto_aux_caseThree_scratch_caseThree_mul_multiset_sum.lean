-- Prove2me | Theorems.hex_51.hex_9c.Thm_Auto_aux_caseThree_scratch_caseThree_mul_multiset_sum
-- name    : Auto.aux_caseThree.scratch_caseThree_mul_multiset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:36:29.724238+00:00
-- url     : https://prove2.me/theorems/519c1ab5-740d-517a-a5ce-da60ca4a73a7
-- title:
--   aux case Three: scratch case Three mul multiset sum
-- statement:
--   The aux case Three construction uses the scratch case Three mul multiset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12502-L12509
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12502-L12509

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

theorem Auto.aux_caseThree.scratch_caseThree_mul_multiset_sum {α : Type*} (a : ℝ) (P : Multiset α)
    (g : α → ℝ) :
    a * (P.map g).sum = (P.map fun q => a * g q).sum := by sorry
