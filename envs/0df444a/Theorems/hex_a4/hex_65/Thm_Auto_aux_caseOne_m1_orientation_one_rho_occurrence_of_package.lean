-- Prove2me | Theorems.hex_a4.hex_65.Thm_Auto_aux_caseOne_m1_orientation_one_rho_occurrence_of_package
-- name    : Auto.aux_caseOne_m1_orientation_one_rho_occurrence_of_package
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:19:59.471601+00:00
-- url     : https://prove2.me/theorems/a465b89a-4e4d-44e2-8d69-3e6087d9bbf9
-- title:
--   Auto: aux case One m1 orientation one rho occurrence of package
-- statement:
--   The orientation-one occurrence bound with the dyadic loss obtained directly
--   from its membership in the H-kernel Gaussian package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6962-L7001
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6962-L7001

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

theorem Auto.aux_caseOne_m1_orientation_one_rho_occurrence_of_package {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (hqu : q.2 = 1)
    (lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ))) (w₀ w₁ : ℝ) :
    (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤
      (4 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
        C_meanFourScaleGaussianKernel 2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lambda) (Real.sqrt 2 * w₀) *
            scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁)) := by sorry
