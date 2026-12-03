-- Prove2me | Theorems.hex_65.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chart_data_f42676b7cedd
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chart_data_f42676b7cedd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:22.228742+00:00
-- url     : https://prove2.me/theorems/6572d615-0df1-585b-a31b-deecc0f9dc9d
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section chart data f42676b7cedd: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section chart data f42676b7ce
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section chart data f42676b7cedd construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section chart data f42676b7cedd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionChart.lean#L119-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionChart.lean#L119-L320

import Mathlib
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9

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
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chart_data_f42676b7cedd (y : (Σ k, ι k) → Ω) (B₁ : ChartBundle O (segreVec y) N E)
    (w w₁ e : Module.Basis (Fin N) Ω E) (x₁ : Fin N → K → ℤ) (hfl₁ : IsFlagFrame y B₁ w₁ x₁)
    (hsame : ∀ i j : Fin N, i < j → w.repr (w₁ i) j = 0) (a₁ : K → ℤ) {L : ℕ}
    (ψ : Fin L → Module.Dual Ω E) (hψ : IsTwistedDualGens y B₁ a₁ ψ)
    (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E) (t : Fin N → Φ) (k : ℕ) (hk : k < N)
    (c : ∀ k, ι k) (hc : segreVec y c ≠ 0) (b : Option (Option K))
    (Xv : Fin L → MRing (bundleIdx (bundleIdx ι M) M') O)
    (hXv : ∀ l, IsWeightedHomogeneous (blockWeight (bundleIdx (bundleIdx ι M) M')) (Xv l) (Pi.single b 1))
    (hXval : ∀ l, aeval (flagClosurePt y w e φ φ' t (k + 1)) (Xv l) =
      genVal w (flagCoord w e t (k + 1)) (ψ l)) :
    ∃ (β δ : K → ℕ) (lam : MRing (bundleIdx (bundleIdx ι M) M') O)
      (Y : Fin L → MRing (bundleIdx (bundleIdx ι M) M') O) (c'' : Fin N → Φ),
      (∀ j, 0 ≤ (β j : ℤ) + (x₁ ⟨k, hk⟩ j - a₁ j)) ∧
      _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog lam (Pi.single b 1 + vdeg (fun j => (β j + (x₁ ⟨k, hk⟩ j - a₁ j)).toNat)) ∧
      aeval (flagClosurePt y w e φ φ' t (k + 1)) lam =
        flagLineCoord w₁ w e t (k + 1) ⟨k, hk⟩ *
          aeval (flagClosurePt y w e φ φ' t (k + 1)) (chartMonoZ O M M' c β) ∧
      (∀ l, IsWeightedHomogeneous (blockWeight (bundleIdx (bundleIdx ι M) M')) (Y l)
        (Pi.single b 1 + vdeg δ)) ∧
      (∀ l, chartMonoZ O M M' c δ * Xv l - Y l ∈ Ideal.span {lam}) ∧
      (∀ l, aeval (flagClosurePt y w e φ φ' t (k + 1)) (Y l) = genVal w c'' (ψ l)) ∧
      (∀ i : Fin N, k ≤ (i : ℕ) → c'' i = 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutChartSection».«chart_data» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chart_data_f42676b7cedd
