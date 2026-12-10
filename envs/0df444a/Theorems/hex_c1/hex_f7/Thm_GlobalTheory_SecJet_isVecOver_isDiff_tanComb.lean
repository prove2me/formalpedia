-- Prove2me | Theorems.hex_c1.hex_f7.Thm_GlobalTheory_SecJet_isVecOver_isDiff_tanComb
-- name    : GlobalTheory.SecJet.isVecOver_isDiff_tanComb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:30:04.476516+00:00
-- url     : https://prove2.me/theorems/c1f77fde-b9c5-5b41-a36e-ad1d35ddf41e
-- title:
--   Sec Jet: is Vec Over is Diff tan Comb
-- statement:
--   The Sec Jet construction uses the is Vec Over is Diff tan Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentCombinationVectorOver.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentCombinationVectorOver.lean#L27-L34

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCombinationVectorOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet

theorem GlobalTheory.SecJet.isVecOver_isDiff_tanComb : ∀ (R : Type) [CommRing R] (P : Out.PolAV (Sp R)) (Q : Out.PolAV (Sp ℂ)) (σ : R →+* ℂ) (ψσ : Q.A.left ⟶ P.A.left) (m : ℕ) (v : Fin m → (epsR R ⟶ P.A)) (v₁ : Fin m → (epsR ℂ ⟶ Q.A)) (x : Fin m → R) (g : ℕ) (u : HolUnif Q.A Q.L g) (W : Fin m → Fin g → ℂ), GlobalTheory.IsPolFibre σ P Q ψσ → (∀ k, IsTangent (v k)) → (∀ k, GlobalTheory.IsVecOver σ ψσ (v k) (v₁ k)) → (∀ k, u.IsDiff (W k) (v₁ k)) → GlobalTheory.IsVecOver σ ψσ (GlobalTheory.SecJet.tanComb x v) (GlobalTheory.SecJet.tanComb (fun k => σ (x k)) v₁) ∧ u.IsDiff (∑ k, σ (x k) • W k) (GlobalTheory.SecJet.tanComb (fun k => σ (x k)) v₁) := by sorry
