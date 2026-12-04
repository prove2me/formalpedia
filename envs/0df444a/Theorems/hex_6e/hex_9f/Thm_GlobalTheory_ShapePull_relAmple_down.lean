-- Prove2me | Theorems.hex_6e.hex_9f.Thm_GlobalTheory_ShapePull_relAmple_down
-- name    : GlobalTheory.ShapePull.relAmple_down
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:28:25.029463+00:00
-- url     : https://prove2.me/theorems/6e9f4206-a6f1-55dc-b1c7-3738c573ce91
-- title:
--   Shape Pull: rel Ample down
-- statement:
--   The Shape Pull construction uses the rel Ample down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ThetaLevelShapePrimitivityPullbackDescent.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ThetaLevelShapePrimitivityPullbackDescent.lean#L74-L89

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleTrivialIsoDescendFieldStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfFieldExtensionBaseChangeStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ShapePull
variable {K : Type} [Field K] {S' : Scheme.{0}} (f : S' ⟶ Sp K)
variable {f}

theorem GlobalTheory.ShapePull.relAmple_down [Nonempty S'] {A : Over (Sp K)} [GrpObj A] (hA : IsAbelianScheme A) {A' : Over S'}
    {φ : A'.left ⟶ A.left} (H : IsPullback φ A'.hom A.hom f) {M : LB A.left} {M' : LB A'.left} (hM : M.IsLB)
    (hM' : M'.IsLB) (a : LBIso M' (M.pull φ)) (c : Out.RelAmple A' M') : Out.RelAmple A M := by sorry
