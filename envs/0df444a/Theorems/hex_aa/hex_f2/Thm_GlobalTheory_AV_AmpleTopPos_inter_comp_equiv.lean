-- Prove2me | Theorems.hex_aa.hex_f2.Thm_GlobalTheory_AV_AmpleTopPos_inter_comp_equiv
-- name    : GlobalTheory.AV.AmpleTopPos.inter_comp_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:45:15.954584+00:00
-- url     : https://prove2.me/theorems/aaf294ed-2e4b-55ad-a1ae-e8dc992c8622
-- title:
--   Ample Top Pos: inter comp equiv
-- statement:
--   The Ample Top Pos construction uses the inter comp equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyTopSelfIntersectionAmplePos.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyTopSelfIntersectionAmplePos.lean#L21-L24

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_e5.hex_c0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_NefEffectiveCones_EventuallyEvalNegOfCoeffNeg
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleClassCechPicardClassIffAmple
import Definitions.hex_1a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsIntegralNoetherianCompact
import Definitions.hex_67.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqDim
import Definitions.hex_cd.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrHomEqAndIsProjOver
import Definitions.hex_4c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntersectionEqLineBundleIntersectiStatement
import Definitions.hex_07.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyTopSelfIntersectionAmplePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AmpleTopPos

theorem GlobalTheory.AV.AmpleTopPos.inter_comp_equiv {K : Type} [Field K] (A : AbVar K) {J J' : Type} [Fintype J] [Fintype J']
    (e : J' ≃ J) (c : J → Pic A.X.left) : inter A (c ∘ e) = inter A c := by sorry
