-- Prove2me | Theorems.hex_d1.hex_86.Thm_Auto_aux_caseTwo_scratch_caseTwo_outer_from_occurrences
-- name    : Auto.aux_caseTwo.scratch_caseTwo_outer_from_occurrences
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:46:54.977891+00:00
-- url     : https://prove2.me/theorems/d1868628-2281-58b9-a6c3-ab50c7bab642
-- title:
--   aux case Two: scratch case Two outer from occurrences
-- statement:
--   The aux case Two construction uses the scratch case Two outer from occurrences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9172-L9219
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L9172-L9219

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

theorem Auto.aux_caseTwo.scratch_caseTwo_outer_from_occurrences {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (R : ℝ → ℝ)
    (hrep : nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      R p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p)))) :
    |nMultiplier γ hkn ι i j v| ≤
      C_hKernelDerivativeEstimateGaussianDomination *
        (P.map fun q => ∫ p : ℝ,
          |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
            aux_kernelBracketProduct q j (v.1 - p, v.2 - p))).sum := by sorry
