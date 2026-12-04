-- Prove2me | Theorems.hex_b0.hex_a6.Thm_GlobalTheory_QkNumberField_exists_numberField_qk
-- name    : GlobalTheory.QkNumberField.exists_numberField_qk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:42.084833+00:00
-- url     : https://prove2.me/theorems/b0a6cc4e-3c47-56c1-9b37-bcd1d07e8686
-- title:
--   Qk Number Field: exists number Field qk
-- statement:
--   The Qk Number Field construction uses the exists number Field qk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldQkPointsComplexDegeneration.lean#L310-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldQkPointsComplexDegeneration.lean#L310-L347

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
open GlobalTheory GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries

theorem GlobalTheory.QkNumberField.exists_numberField_qk : Known → ∀ (K : Type) [Field K] [NumberField K] (σ₁ : K →+* ℂ) (D₁ : Out.DegPre K) (DC : Out.DegPre ℂ) (p : Out.IsPullDeg σ₁ D₁ DC) (n N : ℕ), 0 < n → 0 < N → DC.TauBimult → (∀ y, DC.c y ^ n = 1) → ∃ (K₂ : Type) (_ : Field K₂) (_ : NumberField K₂) (i : K →+* K₂) (σ₂ : K₂ →+* ℂ) (D₂ : Out.DegPre K₂) (q : Out.IsPullDeg i D₁ D₂) (p₂ : Out.IsPullDeg σ₂ D₂ DC), σ₂.comp i = σ₁ ∧ prj p₂ ≫ prj q = prj p ∧ ∀ k : ℕ, k ∣ N → ∀ x : Out.QkPt DC (FractionRing ℂ) k, ∃ x₂, GlobalTheory.ArcPull.IsPullQk p₂ x₂ x := by sorry
