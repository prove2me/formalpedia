-- Prove2me | Theorems.hex_a5.hex_63.Thm_GlobalTheory_WeightDict_exists_pair_ne_zero
-- name    : GlobalTheory.WeightDict.exists_pair_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:58.123479+00:00
-- url     : https://prove2.me/theorems/a563ee3a-a02a-5e89-9d4b-3c5f5869ec58
-- title:
--   Weight Dict: exists pair ne zero
-- statement:
--   The Weight Dict construction uses the exists pair ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicWeightAgreesUnderModularFormDictionary.lean#L26-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicWeightAgreesUnderModularFormDictionary.lean#L26-L69

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_c3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteUnitaryAutFormEqZeroOfFinitePoints
import Definitions.hex_e2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDictionaryCmFieldAutomorphic
import Definitions.hex_41.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUn
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanUnitaryPointsEquivUnitaryGroup
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupFiniteDimensionalRepContainsHighestW
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_2c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHighestWeightVectorDualWeylModuleUpperStatement
import Definitions.hex_bf.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylModuleIntertwinesGLOfUnitaryGroupStatement
import Definitions.hex_e2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicWeightAgreesUnderModularFormDictionary
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Matrix Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.WeightDict

theorem GlobalTheory.WeightDict.exists_pair_ne_zero {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hB0 : B ≠ 0) (hB : ∀ γ x y, B (ρ γ x) (σ γ y) = B x y) {x : V} (hx : x ≠ 0)
    {y : W} (hy : y ≠ 0) : ∃ γ, B (ρ γ x) y ≠ 0 := by sorry
