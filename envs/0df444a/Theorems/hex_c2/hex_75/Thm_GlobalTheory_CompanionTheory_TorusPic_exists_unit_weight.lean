-- Prove2me | Theorems.hex_c2.hex_75.Thm_GlobalTheory_CompanionTheory_TorusPic_exists_unit_weight
-- name    : GlobalTheory.CompanionTheory.TorusPic.exists_unit_weight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:59:39.006301+00:00
-- url     : https://prove2.me/theorems/c27557b2-e9b5-50d6-bdde-243af514efe7
-- title:
--   Torus Pic: exists unit weight
-- statement:
--   The Torus Pic construction uses the exists unit weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PicardClassTrivialBySeesaw.lean#L94-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PicardClassTrivialBySeesaw.lean#L94-L115

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqSingleOfIsUnitCoeff
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDescendThrough
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_7f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PicardClassTrivialBySeesaw
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CechPic
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusPic
open GlobalTheory.UU GlobalTheory.UU.PackageDescent
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G Y : Over S} [GrpObj G]
variable [Module.Free ℤ X] {X' : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.TorusPic.exists_unit_weight {B : Over S} (i : splitTorus S X ⟶ G) (q : G ⟶ B)
    (hiq : ∀ {Z : Over S} (t : Z ⟶ splitTorus S X) (g : Z ⟶ G), ((t ≫ i) * g) ≫ q = g ≫ q)
    (P : (G ⊗ Y).left ⟶ X') (E : B.left ⟶ X') (y₀ : 𝟙_ (Over S) ⟶ Y)
    (hE : (sec G y₀).left ≫ P = q.left ≫ E)
    {N : LB X'} (hN : N.IsLB) (u : LB.Gen (N.pull P)) (hu : u.IsGen) (s : LB.Gen (N.pull E)) (hs : s.IsGen)
    (χ : X) (hw : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G) (y : Z ⟶ Y) (z : Z.left) (J), Good N z J →
      val u (lift ((t ≫ i) * g) y).left z J = gm (𝟙 Z.left) z ⊤ (chV t χ) * val u (lift g y).left z J) :
    ∃ f : Γ(G.left, ⊤)ˣ, ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G) (z : Z.left),
      gm ((t ≫ i) * g).left z ⊤ f = gm (𝟙 Z.left) z ⊤ (chV t χ) * gm g.left z ⊤ f := by sorry
