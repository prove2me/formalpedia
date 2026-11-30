-- Prove2me | Theorems.hex_55.hex_a2.Thm_GlobalTheory_TripleGlue_eq_zero_of_cover
-- name    : GlobalTheory.TripleGlue.eq_zero_of_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:07:24.099134+00:00
-- url     : https://prove2.me/theorems/55a2ba83-b9a1-5a53-b3e8-10f9f6abafbc
-- title:
--   Triple Glue: eq zero of cover
-- statement:
--   The Triple Glue construction uses the eq zero of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTripleGlueTwoOpens.lean#L75-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTripleGlueTwoOpens.lean#L75-L87

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfAppLESectionEqOne
import Definitions.hex_60.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGeometricallyIntegralAbLocusTensorObj
import Definitions.hex_58.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigid
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlueTwo
import Definitions.hex_b0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemOfMemImage
import Definitions.hex_d5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTripleGlueTwoOpens
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.TripleGlue
open GlobalTheory.CechPic

theorem GlobalTheory.TripleGlue.eq_zero_of_cover {X : Scheme.{0}} (P : Over X) (e : 𝟙_ (Over X) ⟶ P) (hs : Smooth P.hom)
    (hg : GeometricallyIntegral P.hom) (hr : IsReduced X) (hab : genericPoints X ⊆ abLocus P) {U V : X.Opens}
    (hUV : U ⊔ V = ⊤) (c : Pic P.left) (h₀ : pull e.left c = 0) (hU : pull (P.hom ⁻¹ᵁ U).ι c = 0)
    (hV : pull (P.hom ⁻¹ᵁ V).ι c = 0) : c = 0 := by sorry
