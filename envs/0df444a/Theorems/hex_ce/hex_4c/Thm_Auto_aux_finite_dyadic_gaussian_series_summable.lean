-- Prove2me | Theorems.hex_ce.hex_4c.Thm_Auto_aux_finite_dyadic_gaussian_series_summable
-- name    : Auto.aux_finite_dyadic_gaussian_series_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:59:07.387653+00:00
-- url     : https://prove2.me/theorems/ce4c852b-a3a2-5fc7-9de3-e6d961ecb2f3
-- title:
--   Auto: aux finite dyadic gaussian series summable
-- statement:
--   The Auto construction uses the aux finite dyadic gaussian series summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5593-L5620
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5593-L5620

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

theorem Auto.aux_finite_dyadic_gaussian_series_summable
    (B : Finset ℕ) (p : ℕ → SequencePair)
    (hp : ∀ b ∈ B, ∀ r : Fin 2, SpacedSequence (p b r))
    (u : ℕ → Fin 2) (j : ℤ) (v : RealPlane) :
    Summable (fun m : Fin 2 → ℕ =>
      aux_gaussianDominationWeight m *
        ∑ b ∈ B, aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p b r k) (u b) j v) := by sorry
