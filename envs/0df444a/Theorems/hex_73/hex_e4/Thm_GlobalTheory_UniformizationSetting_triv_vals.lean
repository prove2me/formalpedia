-- Prove2me | Theorems.hex_73.hex_e4.Thm_GlobalTheory_UniformizationSetting_triv_vals
-- name    : GlobalTheory.UniformizationSetting.triv_vals
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:58:27.328274+00:00
-- url     : https://prove2.me/theorems/73e4ffd6-65d9-5149-bccd-33a7dcfe1794
-- title:
--   Uniformization Setting: triv vals
-- statement:
--   The Uniformization Setting construction uses the triv vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSemiAbelianOfLevel.lean#L137-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSemiAbelianOfLevel.lean#L137-L158

import Mathlib
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_AlgebraLevelSetting
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_f6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MumfordTowerRepWtMulAdd
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {S S' : Scheme.{0}} {G : Over S} {G' H : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  [GrpObj H] {P : CP G} {P' : CP G'} {f : S' ⟶ S} {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
  {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : H ⟶ G'}

theorem GlobalTheory.UniformizationSetting.triv_vals (h : IsCPMap P' P f F hw w) (hj : (i.left ≫ F) ≫ G.hom = H.hom ≫ f)
    {s : LB.Gen (LB.LinComb P.L.L (K := Fin 2) ![i.left ≫ F, H.hom ≫ f ≫ eSec G] ![1, -1])}
    {a : LB.Gen (LB.LinComb P'.L.L (K := Fin 2) ![i.left, (1 : H ⟶ G').left] ![1, -1])}
    (Hs : PMaps w _ _ _ a s (𝟙 _)) {T : Over S'} {z : T.left} {J J'} (hJ : Good P.L.L z J) (hJ' : Good P'.L.L z J') :
    ∃ W : (T ⟶ G') → (T.left.presheaf.stalk z)ˣ,
      (∀ x : T ⟶ H, val s x.left z J = W (x ≫ i) * (W 1)⁻¹ * val a x.left z J') ∧
      (∀ x : T ⟶ H, val P.sym (x.left ≫ i.left ≫ F) z J * W (x ≫ i) = W (x ≫ i)⁻¹ * val P'.sym (x ≫ i).left z J') ∧
      ∀ x y u : T ⟶ H, @id (T.left.presheaf.stalk z)ˣ
          (cubV P.c (T := Over.mk (T.hom ≫ f)) z J (toBase hj x) (toBase hj y) (toBase hj u)) *
          W ((x ≫ i) * (y ≫ i)) * W ((x ≫ i) * (u ≫ i)) * W ((y ≫ i) * (u ≫ i)) * W 1 =
        W ((x ≫ i) * (y ≫ i) * (u ≫ i)) * W (x ≫ i) * W (y ≫ i) * W (u ≫ i) *
          cubV P'.c z J' (x ≫ i) (y ≫ i) (u ≫ i) := by sorry
