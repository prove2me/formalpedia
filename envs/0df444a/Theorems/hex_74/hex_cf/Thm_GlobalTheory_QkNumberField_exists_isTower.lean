-- Prove2me | Theorems.hex_74.hex_cf.Thm_GlobalTheory_QkNumberField_exists_isTower
-- name    : GlobalTheory.QkNumberField.exists_isTower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:41.151888+00:00
-- url     : https://prove2.me/theorems/74cf0b6d-159b-51ed-b6da-090e577e7329
-- title:
--   Qk Number Field: exists is Tower
-- statement:
--   The Qk Number Field construction uses the exists is Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldQkPointsComplexDegeneration.lean#L198-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldQkPointsComplexDegeneration.lean#L198-L237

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
attribute [local instance] gtGroup
variable {K₀ K₁ K : Type} [Field K₀] [Field K₁] [Field K] {α : K₀ →+* K₁} {β : K₁ →+* K} {D₀ : DegPre K₀}
  {D₁ : DegPre K₁} {D : DegPre K}
open GlobalTheory.FieldPull

theorem GlobalTheory.QkNumberField.exists_isTower (h₁ : IsPullDeg α D₀ D₁) (h : IsPullDeg (β.comp α) D₀ D) :
    ∃ h₂ : IsPullDeg β D₁ D, IsTower h₁ h₂ h := by sorry
