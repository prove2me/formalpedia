-- Prove2me | Theorems.hex_7b.hex_47.Thm_Auto_aux_caseOne_m1_integral_le_of_pointwise
-- name    : Auto.aux_caseOne_m1_integral_le_of_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:33.43645+00:00
-- url     : https://prove2.me/theorems/7b478694-9c65-501a-b149-70e8846107ad
-- title:
--   Auto: aux case One m1 integral le of pointwise
-- statement:
--   The Auto construction uses the aux case One m1 integral le of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6673-L6710
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6673-L6710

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

theorem Auto.aux_caseOne_m1_integral_le_of_pointwise
    (w₀ w₁ lam t₀ t₁ K : ℝ) (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (ht₀lam : t₀ ≤ lam) (hK : 0 ≤ K) (f : ℝ → ℝ)
    (hfnon : ∀ p, 0 ≤ f p)
    (hpoint : ∀ p, f p ≤ K *
      ((scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁))) :
    (∫ p : ℝ, f p) ≤ K *
      (2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (Real.sqrt 2 * w₁)) := by sorry
