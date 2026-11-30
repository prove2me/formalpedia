-- Prove2me | Theorems.hex_aa.hex_87.Thm_Auto_aux_finite_dyadic_gaussian_series_summable_of_scales
-- name    : Auto.aux_finite_dyadic_gaussian_series_summable_of_scales
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:07:44.945292+00:00
-- url     : https://prove2.me/theorems/aa8744df-1a6d-5569-a44f-1c3a164603b9
-- title:
--   Auto: aux finite dyadic gaussian series summable of scales
-- statement:
--   Wrapper in the exact `aux_GaussianDominationWitness.scales` shape: the scale pair at
--   `m` is obtained from a fixed base pair by coordinatewise dyadic dilation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6068-L6086
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6068-L6086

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

theorem Auto.aux_finite_dyadic_gaussian_series_summable_of_scales
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : ℕ → Fin 2) (scales : ℕ → (Fin 2 → ℕ) → SequencePair)
    (hscales : ∀ b ∈ B, ∀ m r k,
      scales b m r k = (2 : ℝ) ^ (m r) * p b r k)
    (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ =>
      aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (u b) j v) := by sorry
