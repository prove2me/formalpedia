-- Prove2me | Theorems.hex_bb.hex_87.Thm_GlobalTheory_FamGlue_exists_glued
-- name    : GlobalTheory.FamGlue.exists_glued
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:55.900978+00:00
-- url     : https://prove2.me/theorems/bb87d0ca-4bad-5ff3-82ae-5817a125c217
-- title:
--   Fam Glue: exists glued
-- statement:
--   The Fam Glue construction uses the exists glued property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaFamilyOverThetaPointScheme.lean#L206-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsThetaFamilyOverThetaPointScheme.lean#L206-L266

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullbackStatement
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_e8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyFromVeryDensePointsStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_b4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VeryDenseClosedPointObjectsOfMinimalPrimesStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapeOfGenericPointStatement
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianSchemeStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyOverThetaPointScheme
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamGlue
open ShapePull ThetaClosed
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ}

theorem GlobalTheory.FamGlue.exists_glued (h₁ : Out.Laws) (h₂ : Out.Laws2) (ho : Odd N') {m : ℕ} (hm : 2 ≤ m) (hm' : m ^ 2 ∣ N')
    {em : o →+* ℂ} {C : TObj g (N' ^ 2) J b (spMap em) → Prop} {X : Scheme.{0}} [IsReduced X] [IsLocallyNoetherian X]
    (s : X ⟶ Sp o) (M : LB X) (hM : M.IsLB) (th : Ix g (N' ^ 2) → M.Sec)
    (H : ∀ (R : Type) [CommRing R] (x : Sp R ⟶ X) (v : Ix g (N' ^ 2) → R), IsOpenImmersion x → SecCoord M th x v →
      ∃ t : TObj g (N' ^ 2) J b (x ≫ s), Dense (fromSet em C t) ∧ t.Shape Mat κ ∧ t.HasTh (𝟙 _) v ∧
        ∀ (K : Type) [Field K] [IsAlgClosed K] (z : R →+* K) (t' : TObj g (N' ^ 2) J b (spMap z ≫ x ≫ s)),
          t'.Shape Mat κ → t'.HasTh (𝟙 _) (fun a => z (v a)) → TMap t' t (spMap z)) :
    ∃ t : TObj g (N' ^ 2) J b s, Dense (fromSet em C t) ∧ t.Shape Mat κ ∧
      (∀ (R : Type) [CommRing R] (x : Sp R ⟶ X) (v : Ix g (N' ^ 2) → R), t.HasTh x v ↔ SecCoord M th x v) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ X) (t' : TObj g (N' ^ 2) J b (x ≫ s)) v,
        t'.Shape Mat κ → t'.HasTh (𝟙 _) v → SecCoord M th x v → TMap t' t x := by sorry
