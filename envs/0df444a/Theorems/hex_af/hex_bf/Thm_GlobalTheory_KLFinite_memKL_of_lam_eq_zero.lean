-- Prove2me | Theorems.hex_af.hex_bf.Thm_GlobalTheory_KLFinite_memKL_of_lam_eq_zero
-- name    : GlobalTheory.KLFinite.memKL_of_lam_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T04:53:48.097497+00:00
-- url     : https://prove2.me/theorems/afbfb3d2-35ed-54ee-8d58-fc3af522d720
-- title:
--   KLFinite: mem KL of lam eq zero
-- statement:
--   The KLFinite construction uses the mem KL of lam eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOfLineBundleRationalPointsFiniteClosed.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOfLineBundleRationalPointsFiniteClosed.lean#L32-L45

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatKernelPolarisationCosetsOverDVR
import Definitions.hex_27.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGenThetaOfIsProjBy
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KernelFiniteFlatHolds
import Definitions.hex_62.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleRationalPointsFiniteClosed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KLFinite

theorem GlobalTheory.KLFinite.memKL_of_lam_eq_zero {K : Type} [Field K] {A : Over (Spec (CommRingCat.of K))} [GrpObj A] {L : LB A.left}
    (hL : L.IsLB) (x : 𝟙_ _ ⟶ A) (h : lam (cls L hL) (toUnit A ≫ x) (𝟙 A) = 0) : MemKL A L x := by sorry
