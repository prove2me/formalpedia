-- Prove2me | Theorems.hex_6f.hex_5f.Thm_Auto_aux_finite_dyadic_gaussian_series_integrable_of_scales
-- name    : Auto.aux_finite_dyadic_gaussian_series_integrable_of_scales
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:07.873945+00:00
-- url     : https://prove2.me/theorems/6f5fe748-faa5-58ea-a808-7131c3e4f811
-- title:
--   Auto: aux finite dyadic gaussian series integrable of scales
-- statement:
--   The Auto construction uses the aux finite dyadic gaussian series integrable of scales property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6088-L6117
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6088-L6117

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

theorem Auto.aux_finite_dyadic_gaussian_series_integrable_of_scales
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : ℕ → Fin 2) (scales : ℕ → (Fin 2 → ℕ) → SequencePair)
    (hscales : ∀ b ∈ B, ∀ m r k,
      scales b m r k = (2 : ℝ) ^ (m r) * p b r k)
    (j : ℤ) :
    Integrable (fun v : RealPlane => ∑' m : Fin 2 → ℕ,
      aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm (scales b m) (u b) j v) := by sorry
