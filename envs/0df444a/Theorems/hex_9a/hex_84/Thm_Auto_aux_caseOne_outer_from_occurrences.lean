-- Prove2me | Theorems.hex_9a.hex_84.Thm_Auto_aux_caseOne_outer_from_occurrences
-- name    : Auto.aux_caseOne_outer_from_occurrences
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:37.964136+00:00
-- url     : https://prove2.me/theorems/9a84ab4a-1738-5b2e-b82c-705f082dfcae
-- title:
--   Auto: aux case One outer from occurrences
-- statement:
--   Cancellation plus an H-package estimate reduces the positive-band N bound
--   to the finite sum of its occurrence integrals.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7096-L7145
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7096-L7145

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

theorem Auto.aux_caseOne_outer_from_occurrences {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (w₀ w₁ : ℝ)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (D : ℝ) (S : (SequencePair × Fin 2) → ℝ)
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)))
    (hocc : ∀ q ∈ P, (∫ p : ℝ,
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) ≤ D * S q) :
    |nMultiplier γ hkn ι i j (w₀ - w₁, w₀ + w₁)| ≤
      C_hKernelEstimateGaussianDomination * D * (P.map S).sum := by sorry
