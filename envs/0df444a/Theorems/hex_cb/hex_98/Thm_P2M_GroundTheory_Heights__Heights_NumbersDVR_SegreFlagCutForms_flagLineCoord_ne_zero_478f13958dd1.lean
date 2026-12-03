-- Prove2me | Theorems.hex_cb.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_flagLineCoord_ne_zero_478f13958dd1
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_flagLineCoord_ne_zero_478f13958dd1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:05:34.391778+00:00
-- url     : https://prove2.me/theorems/cb98e7cf-9258-51ae-ab0c-de62f177133d
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms flag Line Coord ne zero 478f13958dd1: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms flag Line Coord ne zero
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms flag Line Coord ne zero 478f13958dd1 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms flag Line Coord ne zero 478f13958dd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutForms.lean#L217-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutForms.lean#L217-L237

import Mathlib
import Definitions.hex_ec.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutForms
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleSectionFormsTools
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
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
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {Ω : Type} [Field Ω] {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E] {Φ : Type} [Field Φ] [Algebra Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_flagLineCoord_ne_zero_478f13958dd1 (w w' e : Module.Basis (Fin N) Ω E)
    (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) (t : Fin N → Φ) (ht : AlgebraicIndependent Ω t)
    (k : ℕ) (hk : k < N) : flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutForms».«flagLineCoord_ne_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_flagLineCoord_ne_zero_478f13958dd1
