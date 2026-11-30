-- Prove2me | Theorems.hex_5d.hex_bf.Thm_Auto_aux_caseTwo_scratch_integrable_mul_of_continuous_bound
-- name    : Auto.aux_caseTwo.scratch_integrable_mul_of_continuous_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:17:23.513951+00:00
-- url     : https://prove2.me/theorems/5dbf7414-858f-5df2-afc5-42dc950c3d71
-- title:
--   aux case Two: scratch integrable mul of continuous bound
-- statement:
--   The aux case Two construction uses the scratch integrable mul of continuous bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9245-L9255
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9245-L9255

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

theorem Auto.aux_caseTwo.scratch_integrable_mul_of_continuous_bound
    {R K : ℝ → ℝ} {C : ℝ} (hR : Continuous R) (hC : 0 ≤ C)
    (hRbound : ∀ p : ℝ, |R p| ≤ C) (hK : Integrable K) :
    Integrable (fun p : ℝ => R p * K p) := by sorry
