-- Prove2me | Theorems.hex_d0.hex_e9.Thm_GlobalTheory_NormDescent_exists_of_pre
-- name    : GlobalTheory.NormDescent.exists_of_pre
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:13.040208+00:00
-- url     : https://prove2.me/theorems/d0e9e750-149f-5825-b758-cd8b7cbd1e73
-- title:
--   Norm Descent: exists of pre
-- statement:
--   The Norm Descent construction uses the exists of pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L376-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L376-L399

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcPull GlobalTheory.TauTwist GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)

theorem GlobalTheory.NormDescent.exists_of_pre (hL : Laws) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (D : DegPre ℂ) (ψ : PsiFam D)
    (hψ : ∀ χ, (ψ χ).IsGen) (D₀ : DegPre k) (h : IsPullDeg (algebraMap k ℂ) D₀ (withPsi D ψ hψ)) (hE : D.PsiEven)
    (hB : D.TauBimult) {n : ℕ} (hn : 0 < n) (hc : ∀ y, D.c y ^ n = 1) (hκ : ∀ y y', kappa hc y y' = 1) :
    ∃ (k₂ : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k₂) (i : k →+* k₂) (D₂ : DegPre k₂)
      (p : IsPullDeg (algebraMap k₂ ℂ) D₂ D) (χ : D₂.P.A.left ⟶ D₀.P.A.left),
      (algebraMap k₂ ℂ).comp i = algebraMap k ℂ ∧ IsPolFibre i D₀.P D₂.P χ ∧ proj p ≫ χ = proj h := by sorry
