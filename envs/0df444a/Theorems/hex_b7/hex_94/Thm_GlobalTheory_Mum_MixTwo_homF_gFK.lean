-- Prove2me | Theorems.hex_b7.hex_94.Thm_GlobalTheory_Mum_MixTwo_homF_gFK
-- name    : GlobalTheory.Mum.MixTwo.homF_gFK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:59:10.320708+00:00
-- url     : https://prove2.me/theorems/b7945015-b5ce-5eae-bda2-06184a69a198
-- title:
--   Mix Two: hom F g FK
-- statement:
--   The Mix Two construction uses the hom F g FK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossRelationHomGivesExpansionTermConvolutionRel.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossRelationHomGivesExpansionTermConvolutionRel.lean#L31-L37

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CrossRelationGivesConvolutionRelation
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfIndepCombStatement
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_26.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRelationUniformisedHomConvolutionExpansiBis
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriedSectionsCrossRelationOfHomStatement
import Definitions.hex_a3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossRelationHomGivesExpansionTermConvolutionRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.FieldBaseChange
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.MixTwo
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ : DegData R I} {A₁ A₂ : PolAV (Sp (FractionRing R))}
  {G₁ G₂ : Over (Sp R)} [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂]

theorem GlobalTheory.Mum.MixTwo.homF_gFK (a : G₁ ⟶ G₂) (F : Type) [Field F] [Algebra (FractionRing R) F] :
    homF a F ≫ UnifPre.gFK (G := G₂) F = UnifPre.gFK (G := G₁) F ≫ a.left := by sorry
