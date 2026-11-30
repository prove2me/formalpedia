-- Prove2me | Theorems.hex_c9.hex_c0.Thm_Auto_aux_caseTwo_scratch_integrable_multiset_sum
-- name    : Auto.aux_caseTwo.scratch_integrable_multiset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:15:59.441241+00:00
-- url     : https://prove2.me/theorems/c9c00c2b-0eed-55e3-b178-27a37856c689
-- title:
--   aux case Two: scratch integrable multiset sum
-- statement:
--   The aux case Two construction uses the scratch integrable multiset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9105-L9116
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9105-L9116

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

theorem Auto.aux_caseTwo.scratch_integrable_multiset_sum {α : Type*} (P : Multiset α)
    (g : α → ℝ → ℝ) (hg : ∀ q ∈ P, Integrable (g q)) :
    Integrable (fun x : ℝ => (P.map fun q => g q x).sum) := by sorry
