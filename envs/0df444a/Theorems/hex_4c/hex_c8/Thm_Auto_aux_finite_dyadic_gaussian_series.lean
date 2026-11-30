-- Prove2me | Theorems.hex_4c.hex_c8.Thm_Auto_aux_finite_dyadic_gaussian_series
-- name    : Auto.aux_finite_dyadic_gaussian_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:13:50.086636+00:00
-- url     : https://prove2.me/theorems/4cc889ed-32f6-5a94-9792-78b178be7942
-- title:
--   Auto: aux finite dyadic gaussian series
-- statement:
--   The two analytic tail fields of a Gaussian-domination witness, for any finite family of
--   base scale pairs and their coordinatewise dyadic dilates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6123-L6142
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6123-L6142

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

theorem Auto.aux_finite_dyadic_gaussian_series
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : ℕ → Fin 2) (scales : ℕ → (Fin 2 → ℕ) → SequencePair)
    (hscales : ∀ b ∈ B, ∀ m r k,
      scales b m r k = (2 : ℝ) ^ (m r) * p b r k) :
    (∀ j : ℤ, ∀ v : RealPlane,
      Summable (fun m : Fin 2 → ℕ =>
        aux_gaussianDominationWeight m *
          ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (u b) j v)) ∧
    (∀ j : ℤ, Integrable (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
      aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (u b) j v)) := by sorry
