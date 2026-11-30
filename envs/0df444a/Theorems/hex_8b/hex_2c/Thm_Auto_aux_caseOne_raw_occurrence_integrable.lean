-- Prove2me | Theorems.hex_8b.hex_2c.Thm_Auto_aux_caseOne_raw_occurrence_integrable
-- name    : Auto.aux_caseOne_raw_occurrence_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:29:02.10915+00:00
-- url     : https://prove2.me/theorems/8b2cce70-b6aa-532d-8f9d-4018b743a4e7
-- title:
--   Auto: aux case One raw occurrence integrable
-- statement:
--   The raw rho-difference times any one H-package bracket product is integrable.
--   For this bookkeeping step a uniform boundedness consequence of the positive
--   rho estimate is sufficient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7480-L7576
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7480-L7576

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

theorem Auto.aux_caseOne_raw_occurrence_integrable {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (w₀ w₁ : ℝ) :
    Integrable (fun p : ℝ =>
      |nMultiplierRho γ hkn ι i j (w₀ + p) - nMultiplierRho γ hkn ι i j w₀| *
        aux_kernelBracketProduct q j (-w₁ - p, w₁ - p)) := by sorry
