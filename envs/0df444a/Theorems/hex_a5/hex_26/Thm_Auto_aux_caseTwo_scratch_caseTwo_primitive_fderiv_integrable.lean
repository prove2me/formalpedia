-- Prove2me | Theorems.hex_a5.hex_26.Thm_Auto_aux_caseTwo_scratch_caseTwo_primitive_fderiv_integrable
-- name    : Auto.aux_caseTwo.scratch_caseTwo_primitive_fderiv_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:51:33.569581+00:00
-- url     : https://prove2.me/theorems/a5260864-e8f5-5ef2-8808-e35b8e081e21
-- title:
--   aux case Two: scratch case Two primitive fderiv integrable
-- statement:
--   The derivative H package supplies the final integrability input of Iic integration
--   by parts, once every primitive-weighted occurrence has been shown integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9485-L9508
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9485-L9508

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

theorem Auto.aux_caseTwo.scratch_caseTwo_primitive_fderiv_integrable {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (R : ℝ → ℝ) (hRcont : Continuous R)
    (hfderiv : ∀ p : ℝ,
      fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1 =
        -aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p)))) :
    Integrable (fun p : ℝ => R p *
      fderiv ℝ (fun q : ℝ => hMultiplier γ i j (v.1 - q, v.2 - q)) p 1) := by sorry
