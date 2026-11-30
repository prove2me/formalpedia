-- Prove2me | Theorems.hex_a2.hex_c8.Thm_Auto_aux_caseTwo_scratch_caseTwo_u1_primitive_occurrence
-- name    : Auto.aux_caseTwo.scratch_caseTwo_u1_primitive_occurrence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:56:51.917278+00:00
-- url     : https://prove2.me/theorems/a2c8e38c-2e23-59b2-98d2-49da59b1a5e6
-- title:
--   aux case Two: scratch case Two u1 primitive occurrence
-- statement:
--   The aux case Two construction uses the scratch case Two u1 primitive occurrence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9979-L10059
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9979-L10059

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

theorem Auto.aux_caseTwo.scratch_caseTwo_u1_primitive_occurrence
    (q : SequencePair × Fin 2) (j : ℤ) (w0 w1 lambda A r : ℝ) (R : ℝ → ℝ)
    (hqu : q.2 = 1) (hq0 : SpacedSequence (q.1 0)) (hq1 : SpacedSequence (q.1 1))
    (hlambda : 0 < lambda) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hscale : Real.sqrt 2 * lambda ≤ q.1 0 j)
    (hratio : lambda * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) ≤ r)
    (hR : ∀ p : ℝ, |R p| ≤ A * lambda * scaledBracketBump 2 lambda p)
    (hint : Integrable (fun p : ℝ =>
      scaledBracketBump 2 lambda p *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) :
    (∫ p : ℝ, |R p| * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) ≤
      4 * A * r * C_twoBumpEstimate 2 2 *
        aux_kernelBracketProduct q j (w0 - w1, w0 + w1) := by sorry
