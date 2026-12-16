-- Prove2me | Theorems.hex_a9.hex_cc.Thm_GlobalTheory_Mum_exists_coefData_of_ne_zero
-- name    : GlobalTheory.Mum.exists_coefData_of_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:05:23.422638+00:00
-- url     : https://prove2.me/theorems/a9cc63fc-4434-5d81-a4f2-c6bf3a00f78d
-- title:
--   Mum: exists coef Data of ne zero
-- statement:
--   The Mum construction uses the exists coef Data of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoefficientDataOfNonzeroSection.lean#L80-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoefficientDataOfNonzeroSection.lean#L80-L160

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomain
import Definitions.hex_51.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGen
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegDataPsiOfSectionNonzeroFibres
import Definitions.hex_4b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBase
import Definitions.hex_b5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitMapSnd
import Definitions.hex_68.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPsiThetaExpansionPsiRelation
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitValEqMul
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_98.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EgaBundleFromLaws
import Definitions.hex_29.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiRelOfExpTStatement
import Definitions.hex_d8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ForallTermNeZeroOfPsiRelationStatement
import Definitions.hex_0a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RigidificationComparisonUniformisationStatement
import Definitions.hex_e7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiCmpOfSecCmpStatement
import Definitions.hex_2f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenDescendBaseChangeStatement
import Definitions.hex_14.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TauBimultOfBaseChangeStatement
import Definitions.hex_83.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSectionNonzeroFibresLocalRingStatement
import Definitions.hex_a5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTwistedSectionThetaTranslateCoefStatement
import Definitions.hex_67.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiScalarMemOfPsiMemIdealStatement
import Definitions.hex_7a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiScalarEqExpansionCoefRatioStatement
import Definitions.hex_c8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionPreUniformisedCompleteNormalStatement
import Definitions.hex_24.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackNonzeroSectionInjectiveDomainMapStatement
import Definitions.hex_03.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroExpansionTermCompleteDVRStatement
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiScalarNsmulEqUnitMulPowSqStatement
import Definitions.hex_10.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatedThetaCoefficientSectionStatement
import Definitions.hex_0d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecIsMulOfBaseMultipleThetaSectionStatement
import Definitions.hex_6d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecIsMulOfTranslatedThetaCoefficientProportionalStatement
import Definitions.hex_86.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoefficientDataOfNonzeroSection
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_coefData_of_ne_zero : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegPre R) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (U : GlobalTheory.UU.PreU (maximalIdeal R) D A G) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (φ : R →+* V) (D' : DegData V (maximalIdeal V)) (A' : PolAV (Sp (FractionRing V))) (G' : Over (Sp V)) [GrpObj G'] [IsCommMonObj G'] (U' : GlobalTheory.UU.PreU (maximalIdeal V) D'.toPre A' G') (U₀ : Unif (maximalIdeal V) D' A' G') (F : G'.left ⟶ G.left), GlobalTheory.LN.Cmp φ U U' F → GlobalTheory.LN.CDvr V → Function.Injective φ → (maximalIdeal V).comap φ = maximalIdeal R → GlobalTheory.LN.Under U' U₀.toUnifPre → ∃ (σ : U.SecGT (𝟙_ _) 1) (f g : ∀ α, GlobalTheory.UU.SecBT D (𝟙_ _) 1 α) (q : R), q ≠ 0 ∧ U.ExpT (𝟙_ _) 1 σ f ∧ (∀ α, ReciprocityTheory.ChartRestriction.G.DVR.SecIsMul (𝟙_ _ ⊗ D.P.A).hom q (f α) (g α)) ∧ GlobalTheory.PsiRing.FibNZ (𝟙_ _ ⊗ D.P.A).hom (g 0) ∧ ∀ α, α ≠ 0 → ∃ a ∈ maximalIdeal R, ∃ h : GlobalTheory.UU.SecBT D (𝟙_ _) 1 α, ReciprocityTheory.ChartRestriction.G.DVR.SecIsMul (𝟙_ _ ⊗ D.P.A).hom a (g α) h := by sorry
