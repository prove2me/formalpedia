-- Prove2me | Theorems.hex_7b.hex_da.Thm_Auto_aux_caseOne_integrable_multiset_sum
-- name    : Auto.aux_caseOne_integrable_multiset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:06:34.906949+00:00
-- url     : https://prove2.me/theorems/7bdab562-7b7b-5292-b63a-a1ca4f1b6220
-- title:
--   Auto: aux case One integrable multiset sum
-- statement:
--   Integrability of a finite multiset sum follows from integrability of its
--   occurrences.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7007-L7018
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7007-L7018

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

theorem Auto.aux_caseOne_integrable_multiset_sum {α : Type*} (P : Multiset α)
    (g : α → ℝ → ℝ) (hg : ∀ q ∈ P, Integrable (g q)) :
    Integrable (fun x : ℝ => (P.map fun q => g q x).sum) := by sorry
