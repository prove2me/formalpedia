-- Prove2me | Theorems.hex_9a.hex_fa.Thm_GlobalTheory_UniformizationSetting_exists_genWt_of_base
-- name    : GlobalTheory.UniformizationSetting.exists_genWt_of_base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:57:55.401107+00:00
-- url     : https://prove2.me/theorems/9afa42c3-b59f-52c7-815a-d80c6a7616a5
-- title:
--   Uniformization Setting: exists gen Wt of base
-- statement:
--   The Uniformization Setting construction uses the exists gen Wt of base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSemiAbelianOfLevel.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsSemiAbelianOfLevel.lean#L26-L44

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
variable {S A Y₁ Y₂ : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] {i : splitTorus S X ⟶ G}
  {L : LB A}

theorem GlobalTheory.UniformizationSetting.exists_genWt_of_base (hL : L.IsLB) {F₁ : G.left ⟶ Y₁} {F₂ : G.left ⟶ Y₂}
    (h₁ : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G), ((t ≫ i) * g).left ≫ F₁ = g.left ≫ F₁)
    (h₂ : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (g : Z ⟶ G), ((t ≫ i) * g).left ≫ F₂ = g.left ≫ F₂)
    {K₁ K₂ K₀ : Type} [Fintype K₁] [Fintype K₂] [Fintype K₀] {φ₁ : K₁ → (Y₁ ⟶ A)} {ε₁ : K₁ → ℤ}
    {φ₂ : K₂ → (Y₂ ⟶ A)} {ε₂ : K₂ → ℤ} {φ₀ : K₀ → (S ⟶ A)} {ε₀ : K₀ → ℤ}
    (hw : ∃ w : LB.Gen (LB.LinComb L φ₀ ε₀), w.IsGen)
    (hs : ∀ (U : Type) [CommGroup U] (f : (G.left ⟶ A) → U),
      (∏ k, f (F₁ ≫ φ₁ k) ^ ε₁ k) * ∏ k, f (G.hom ≫ φ₀ k) ^ ε₀ k = ∏ k, f (F₂ ≫ φ₂ k) ^ ε₂ k) {χ : X}
    (h : ∃ u : LB.Gen ((LB.LinComb L φ₁ ε₁).pull F₁), u.IsGen ∧ ∀ j, IsWt i _ (u.s j).val χ) :
    ∃ u : LB.Gen ((LB.LinComb L φ₂ ε₂).pull F₂), u.IsGen ∧ ∀ j, IsWt i _ (u.s j).val χ := by sorry
