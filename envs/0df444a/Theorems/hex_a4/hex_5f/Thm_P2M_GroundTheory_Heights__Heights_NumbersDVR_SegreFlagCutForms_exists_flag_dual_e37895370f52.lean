-- Prove2me | Theorems.hex_a4.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_flag_dual_e37895370f52
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_flag_dual_e37895370f52
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:05:34.812674+00:00
-- url     : https://prove2.me/theorems/a45fb291-8233-5988-8b1f-53b0d8e867e5
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms exists flag dual e37895370f52: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms exists flag dual e37895370f52
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms exists flag dual e37895370f52 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms exists flag dual e37895370f52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutForms.lean#L25-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutForms.lean#L25-L134

import Mathlib
import Definitions.hex_ec.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutForms
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleSectionFormsTools
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9
import Theorems.hex_66.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_exists_flag_dual_ed946381b07c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [Algebra R Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ} {E : Type} [AddCommGroup E]
  [Module Ω E]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_flag_dual_e37895370f52 (y : (Σ k, ι k) → Ω) (B : ChartBundle R (segreVec y) N E)
    (w : Module.Basis (Fin N) Ω E) (b : Fin N → K → ℤ) (hfl : IsFlagFrame y B w b)
    (c : ∀ k, ι k) (hc : segreVec y c ≠ 0) (i : Fin N) :
    ∃ ψ : Module.Dual Ω E, (∀ v ∈ B.lat c, ψ v ∈ chartRing R (segreVec y) c) ∧
      (∀ j, j < i → ψ (w j) = 0) ∧ ψ (w i) = (chartPow y c (b i))⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutForms».«exists_flag_dual» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_flag_dual_e37895370f52
