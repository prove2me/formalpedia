-- Prove2me | Theorems.hex_ca.hex_59.Thm_GlobalTheory_NormDescent_val_tau_ratio
-- name    : GlobalTheory.NormDescent.val_tau_ratio
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:34.226641+00:00
-- url     : https://prove2.me/theorems/ca590712-f7b8-5854-aa9f-762462897637
-- title:
--   Norm Descent: val tau ratio
-- statement:
--   The Norm Descent construction uses the val tau ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L260-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L260-L269

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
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
variable {k K : Type} [Field k] [Field K] (β : k →+* K) (D : DegPre K) (ψ : PsiFam D) (hψ : ∀ χ, (ψ χ).IsGen)
  (u : D.X → (FractionRing K)ˣ) (hu : ∀ χ (z : (TK K).left) J, Good D.P.L z J → val (D.psi χ) (𝟙 _) z J =
      unitAt (A := FractionRing K) (Z := (TK K).left) (𝟙 _) z (u χ) * val (ψ χ) (𝟙 _) z J)
include hu

theorem GlobalTheory.NormDescent.val_tau_ratio (a b : D.X) {z : (TK K).left} {J} (hJ : Good D.P.L z J) : val (D.tau a b) (𝟙 _) z J =
    unitAt (A := FractionRing K) (Z := (TK K).left) (𝟙 _) z (polar u a b) *
      val ((withPsi D ψ hψ).tau a b) (𝟙 _) z J := by sorry
