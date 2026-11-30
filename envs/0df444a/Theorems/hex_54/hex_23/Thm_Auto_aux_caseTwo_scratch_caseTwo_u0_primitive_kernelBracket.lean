-- Prove2me | Theorems.hex_54.hex_23.Thm_Auto_aux_caseTwo_scratch_caseTwo_u0_primitive_kernelBracket
-- name    : Auto.aux_caseTwo.scratch_caseTwo_u0_primitive_kernelBracket
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:53:20.963847+00:00
-- url     : https://prove2.me/theorems/5423ad2e-7744-411c-b77d-f78113290705
-- title:
--   aux case Two: scratch case Two u0 primitive kernel Bracket
-- statement:
--   Orientation-zero kernel-product form of the preceding primitive lifting.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9635-L9682
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9635-L9682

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

theorem Auto.aux_caseTwo.scratch_caseTwo_u0_primitive_kernelBracket
    (q : SequencePair × Fin 2) (j : ℤ) (v : RealPlane)
    (lam A r : ℝ) (R : ℝ → ℝ)
    (hqu : q.2 = 0) (hq₀ : SpacedSequence (q.1 0))
    (hq₁ : SpacedSequence (q.1 1))
    (hlam : 0 < lam) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hratio : lam * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) ≤ r)
    (hR : ∀ p : ℝ, |R p| ≤ A * lam * scaledBracketBump 2 lam p)
    (hint : Integrable (fun p : ℝ =>
      scaledBracketBump 2 lam p *
        (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p))))
    (hscalar :
      (∫ p : ℝ, scaledBracketBump 2 lam p *
        (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          (scaledBracketBump 2 (q.1 0 j) (v.1 - p) *
            scaledBracketBump 2 (q.1 1 j) (v.2 - p)))) ≤
        9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
          ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
          (scaledBracketBump 2 (q.1 0 j) v.1 *
              scaledBracketBump 2 (max lam (q.1 1 j)) v.2 +
            scaledBracketBump 2 lam v.1 *
              scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
            scaledBracketBump 2 lam ((v.1 + v.2) / Real.sqrt 2) *
              scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
                ((v.1 - v.2) / Real.sqrt 2))) :
    (∫ p : ℝ, |R p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤
      9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 (q.1 0 j) v.1 *
            scaledBracketBump 2 (max lam (q.1 1 j)) v.2 +
          scaledBracketBump 2 lam v.1 *
            scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
          scaledBracketBump 2 lam ((v.1 + v.2) / Real.sqrt 2) *
            scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
              ((v.1 - v.2) / Real.sqrt 2)) := by sorry
