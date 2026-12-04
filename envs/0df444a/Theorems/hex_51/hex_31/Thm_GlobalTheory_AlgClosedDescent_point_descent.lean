-- Prove2me | Theorems.hex_51.hex_31.Thm_GlobalTheory_AlgClosedDescent_point_descent
-- name    : GlobalTheory.AlgClosedDescent.point_descent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:06.371663+00:00
-- url     : https://prove2.me/theorems/5131b1b1-2320-5d51-a4b9-613dac8d5f88
-- title:
--   Alg Closed Descent: point descent
-- statement:
--   The Alg Closed Descent construction uses the point descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtalePointOfExt.lean#L176-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEtalePointOfExt.lean#L176-L215

import Mathlib
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableExtensionMultiplesOfSemistable
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_6c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupEqRangeOfLists
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_87.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OActDescendOfGenerators
import Definitions.hex_8e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasePointOfFiniteEtaleOverAlgClosedStatement
import Definitions.hex_98.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianEndomorphismSpreadSpecialiseStatement
import Definitions.hex_15.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadEndomorphismTorsionSectionEqSpecialisationStatement
import Definitions.hex_15.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtalePointOfExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.AlgClosedDescent
variable {k₀ K : Type} [Field k₀] [IsAlgClosed k₀] [Field K] [Algebra k₀ K]

theorem GlobalTheory.AlgClosedDescent.point_descent (B : Over (Sp k₀)) [GrpObj B] (hB : IsAbelianScheme B) (n : ℕ)
    (hn : (n : k₀) ≠ 0) (y : 𝟙_ (Over (Sp K)) ⟶ (Over.pullback (spMap (algebraMap k₀ K))).obj B)
    (z₀ : 𝟙_ (Over (Sp k₀)) ⟶ B)
    (hz : (y ^ n).left ≫ pullback.fst B.hom (spMap (algebraMap k₀ K)) = spMap (algebraMap k₀ K) ≫ z₀.left) :
    ∃! y₀ : 𝟙_ (Over (Sp k₀)) ⟶ B, y₀ ^ n = z₀ ∧
      y.left ≫ pullback.fst B.hom (spMap (algebraMap k₀ K)) = spMap (algebraMap k₀ K) ≫ y₀.left := by sorry
