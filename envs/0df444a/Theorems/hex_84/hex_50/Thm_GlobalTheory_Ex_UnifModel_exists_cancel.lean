-- Prove2me | Theorems.hex_84.hex_50.Thm_GlobalTheory_Ex_UnifModel_exists_cancel
-- name    : GlobalTheory.Ex.UnifModel.exists_cancel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:12:58.000049+00:00
-- url     : https://prove2.me/theorems/8450a5bc-00f0-5329-b081-5fd173d56846
-- title:
--   Unif Model: exists cancel
-- statement:
--   The Unif Model construction uses the exists cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ModuliModelUltrametricPoints.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ModuliModelUltrametricPoints.lean#L63-L77

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFinsetFactor
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnifModel

theorem GlobalTheory.Ex.UnifModel.exists_cancel {S S' S'' : Scheme.{0}} {G : Over S} {B : Over S'} {A : Over S''} [GrpObj G] [GrpObj B] [GrpObj A]
    {f : S' ⟶ S} {g : S'' ⟶ S'} {a : A.left ⟶ G.left} {b : B.left ⟶ G.left} (ha : IsGrpPullback A G (g ≫ f) a)
    (hb : IsGrpPullback B G f b) {L : LB G.left} {M : LB B.left} {N : LB A.left} (hL : L.IsLB) (hM : M.IsLB)
    (hN : N.IsLB) (eN : LBIso N (L.pull a)) (eM : LBIso M (L.pull b)) :
    ∃ φ : A.left ⟶ B.left, IsGrpPullback A B g φ ∧ LBIso N (M.pull φ) ∧
      ∀ (u : A ⟶ A) (v : B ⟶ B) (w : G.left ⟶ G.left), u.left ≫ a = a ≫ w → v.left ≫ b = b ≫ w →
        u.left ≫ φ = φ ≫ v.left := by sorry
