-- Prove2me | Theorems.hex_5c.hex_46.Thm_GlobalTheory_ArcExtForm_exists_arcData_mul_ram
-- name    : GlobalTheory.ArcExtForm.exists_arcData_mul_ram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:10:07.758759+00:00
-- url     : https://prove2.me/theorems/5c466160-6bd5-5e56-b89e-40b556faa8e4
-- title:
--   Arc Ext Form: exists arc Data mul ram
-- statement:
--   The Arc Ext Form construction uses the exists arc Data mul ram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonomialLevelFormDvrPoint.lean#L115-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonomialLevelFormDvrPoint.lean#L115-L204

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionOfMonoStatement
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_24.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataPsiValuationEqHalfForm
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordOfIsPullDegId
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_2f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodForm
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabDescentOfFieldExtension
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonomialLevelFormDvrPoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open scoped CategoryTheory.Obj BigOperators
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ArcExtForm
open ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.ArcExtForm.exists_arcData_mul_ram : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (X : GMod Xo c) (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ ϖ : W, Irreducible ϖ → ∀ (y : Sp W ⟶ X.X) (t : SAB H (Sp W)) (_ : SABMap t X.t y) (P : PELUnif (maximalIdeal W) t), Set.range (jK W ≫ y) ⊆ Set.range X.j → ∀ be ∈ levelForms H 1 P.D.toPre.X, IsMonomial P.D.toPre ![ϖ] ![be] → Nontrivial P.D.toPre.X → ∃ (T' : CDVR) (g : W →+* T'.V) (ϖ' : T'.V) (k : ℕ) (b' : 𝓞 c.F →+* T'.V) (a : ArcIn D l (algebraMap (𝓞 c.F) c.F) T'.V b') (e' : a.D₀.X ≃ₗ[𝓞 E] P.D.toPre.X), Function.Injective g ∧ IsLocalHom g ∧ Irreducible ϖ' ∧ 0 < k ∧ Associated (g ϖ) (ϖ' ^ k) ∧ (spMap g ≫ y) ≫ X.s = spMap b' ∧ Set.range (jK T'.V ≫ spMap g ≫ y) ⊆ Set.range X.j ∧ X.HasArcData a (Ideal.span {ϖ'}) (RingHom.id T'.V) ϖ' (spMap g ≫ y) ∧ ∀ u v, a.be u v = (k : ℤ) * be (e' u) (e' v) := by sorry
