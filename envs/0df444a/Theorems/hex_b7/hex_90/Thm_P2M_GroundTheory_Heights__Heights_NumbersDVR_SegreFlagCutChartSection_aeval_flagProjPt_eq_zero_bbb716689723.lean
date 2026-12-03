-- Prove2me | Theorems.hex_b7.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_aeval_flagProjPt_eq_zero_bbb716689723
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_aeval_flagProjPt_eq_zero_bbb716689723
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:21.926036+00:00
-- url     : https://prove2.me/theorems/b790dd03-7fb8-57c0-883d-5ddf4c39e5d8
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section aeval flag Proj Pt eq zero bbb716689723: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section aeval
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section aeval flag Proj Pt eq zero bbb716689723 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section aeval flag Proj Pt eq zero bbb716689723 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionChart.lean#L44-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionChart.lean#L44-L60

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_aeval_flagProjPt_eq_zero_bbb716689723 {K' : Type} (j : K' ↪ Option (Option K)) (y : (Σ k, ι k) → Ω)
    (w e : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E)
    {t : Fin N → Φ} (ht : AlgebraicIndependent Ω t) (k : ℕ)
    {q : MRing (fun o => bundleIdx (bundleIdx ι M) M' (j o)) O}
    (hq : q ∈ pointIdeal O (flagProjPt j y w e φ φ' t k)) (t' : Fin N → Φ) :
    aeval (flagProjPt j y w e φ φ' t' k) q = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutChartSection».«aeval_flagProjPt_eq_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_aeval_flagProjPt_eq_zero_bbb716689723
