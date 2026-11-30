-- Prove2me | Theorems.hex_be.hex_1f.Thm_Auto_aux_caseTwo_scratch_caseTwo_decay_mul_integrable
-- name    : Auto.aux_caseTwo.scratch_caseTwo_decay_mul_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:25:35.913162+00:00
-- url     : https://prove2.me/theorems/be1f724b-5054-5967-a068-2f195d09ffd4
-- title:
--   aux case Two: scratch case Two decay mul integrable
-- statement:
--   A cubic bracket tail makes the original rho-times-H term integrable whenever the
--   translated H slice is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9462-L9479
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9462-L9479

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

theorem Auto.aux_caseTwo.scratch_caseTwo_decay_mul_integrable
    {rho g : ℝ → ℝ} {A s : ℝ}
    (hrhoCont : Continuous rho) (hA : 0 ≤ A) (hs : 0 < s)
    (hdecay : ∀ p : ℝ, |rho p| ≤ A * scaledBracketBump 3 s p)
    (hg : Integrable g) :
    Integrable (fun p : ℝ => rho p * g p) := by sorry
