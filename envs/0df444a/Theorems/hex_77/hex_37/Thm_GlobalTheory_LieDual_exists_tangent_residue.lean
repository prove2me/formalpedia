-- Prove2me | Theorems.hex_77.hex_37.Thm_GlobalTheory_LieDual_exists_tangent_residue
-- name    : GlobalTheory.LieDual.exists_tangent_residue
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T06:44:09.519096+00:00
-- url     : https://prove2.me/theorems/7737f240-53e1-5811-a0a5-2eb1e873c7dd
-- title:
--   Lie Dual: exists tangent residue
-- statement:
--   The Lie Dual construction uses the exists tangent residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTangentVectorFunctionalGlobalFormsAbelianS.lean#L290-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTangentVectorFunctionalGlobalFormsAbelianS.lean#L290-L324

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_13.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechDeRhamComparisonBijectiveCupSmooth
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeOfCrystallineComparisonStatement
import Definitions.hex_ea.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafComparisonInjectiveStatement
import Definitions.hex_c6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomologyStatement
import Definitions.hex_61.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormValueOnTangentVectorEqZeroOfGlobalFormZeroStatement
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpFormEqZeroOfTangent
import Definitions.hex_e5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveOfLocalBasis
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_97.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorFunctionalGlobalFormsAbelianS
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_04.hex_d3.Thm_GlobalTheory_ShFam_FinalTheorems_glob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieDual
variable {R R' : Type} [CommRing R] [CommRing R']
set_option maxHeartbeats 1600000

theorem GlobalTheory.LieDual.exists_tangent_residue (hC : GlobalTheory.Published.CrystallineSmoothLift)
    (hH : GlobalTheory.Published.AbelianHodgeDeRham) (K : Type) [Field K] [Algebra R K]
    (hσ : Function.Surjective (algebraMap R K)) (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (g : ℕ)
    (hab : IsAbelianScheme A) (hdim : SmoothOfRelativeDimension g A.hom)
    (ψ : Module.Dual R (GlobForm (A.hom ≫ 𝟙 (Sp R)))) :
    ∃ v : Serre.Lie (Serre.intAct A), ∀ f,
      algebraMap R K (tanVal v.hom f) = algebraMap R K (ψ (glob _ f)) := by sorry
