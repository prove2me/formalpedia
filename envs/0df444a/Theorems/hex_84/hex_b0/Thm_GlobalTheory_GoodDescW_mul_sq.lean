-- Prove2me | Theorems.hex_84.hex_b0.Thm_GlobalTheory_GoodDescW_mul_sq
-- name    : GlobalTheory.GoodDescW.mul_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:37:47.061394+00:00
-- url     : https://prove2.me/theorems/84b0cfc9-afef-57fa-a6da-f87385da0f13
-- title:
--   Good Desc W: mul sq
-- statement:
--   The Good Desc W construction uses the mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGoodReductionOfUnramifiedAbelianSchemeModel.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGoodReductionOfUnramifiedAbelianSchemeModel.lean#L54-L65

import Mathlib
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_a7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTripleOfAbelianModelDedekind
import Definitions.hex_04.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveSpMapOfDvrStatement
import Definitions.hex_0d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecFractionFieldIsPullbackOfUnramifiedStatement
import Definitions.hex_26.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescOfFlatOfSchemeTheoreticallyDominantBasStatement
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGoodReductionOfUnramifiedAbelianSchemeModel
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GoodDescW
set_option autoImplicit false
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S} {φ : G'.left ⟶ G.left}

theorem GlobalTheory.GoodDescW.mul_sq (h : IsGrpPullback G' G f φ) (φ₂ : (G' ⊗ G').left ⟶ (G ⊗ G).left)
    (h₁ : φ₂ ≫ (fst G G).left = (fst G' G').left ≫ φ) (h₂ : φ₂ ≫ (snd G G).left = (snd G' G').left ≫ φ) :
    φ₂ ≫ μ[G].left = μ[G'].left ≫ φ := by sorry
