-- Prove2me | Theorems.hex_76.hex_13.Thm_Auto_aux_caseTwo_scratch_integrable_mul_fderiv_from_package
-- name    : Auto.aux_caseTwo.scratch_integrable_mul_fderiv_from_package
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:47:07.171157+00:00
-- url     : https://prove2.me/theorems/7613e3eb-2fba-5fbc-87f4-041c8a2c7736
-- title:
--   aux case Two: scratch integrable mul fderiv from package
-- statement:
--   The aux case Two construction uses the scratch integrable mul fderiv from package property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9323-L9350
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9323-L9350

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

theorem Auto.aux_caseTwo.scratch_integrable_mul_fderiv_from_package
    {R g : ℝ → ℝ} {α : Type*} (Rcont : Continuous R)
    (P : Multiset α) (C : ℝ) (B : α → ℝ → ℝ)
    (hbound : ∀ p : ℝ,
      |fderiv ℝ g p 1| ≤ C * (P.map fun q => B q p).sum)
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ => |R p| * B q p)) :
    Integrable (fun p : ℝ => R p * fderiv ℝ g p 1) := by sorry
