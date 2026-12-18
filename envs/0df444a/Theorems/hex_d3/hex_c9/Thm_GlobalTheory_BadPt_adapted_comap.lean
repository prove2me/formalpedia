-- Prove2me | Theorems.hex_d3.hex_c9.Thm_GlobalTheory_BadPt_adapted_comap
-- name    : GlobalTheory.BadPt.adapted_comap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:11:20.5916+00:00
-- url     : https://prove2.me/theorems/d3c93cb5-ef3b-53f8-a171-9ade8b8c0435
-- title:
--   Bad Pt: adapted comap
-- statement:
--   The Bad Pt construction uses the adapted comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianGenericIsogenyExtension.lean#L48-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianGenericIsogenyExtension.lean#L48-L123

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_c1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsTo
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionCompleteToDvrStatement
import Definitions.hex_61.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionOverCodimOnePointsStatement
import Definitions.hex_17.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationVectorBundleAbelianPullbackStatement
import Definitions.hex_51.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplecticStatement
import Definitions.hex_bd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisiblePolarizationLiftGenericFibreStatement
import Definitions.hex_1f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleHomDualExtendsIntegralStatement
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleWeilPairingIntegralExtensionStatement
import Definitions.hex_d7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionLagrangianSignStatement
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleEndomorphismCommuteExtensionStatement
import Definitions.hex_1b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianExtensionAbelianGenericHenselianStatement
import Definitions.hex_18.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleTowerBaseChangeMapExistsStatement
import Definitions.hex_a0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleInclusionCompatibleTowersStatement
import Definitions.hex_fc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeCharPStatement
import Definitions.hex_b3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingExistsOfCubeTheoremStatement
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingAntisymmetricOfSymmetricStatement
import Definitions.hex_66.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingAdjointEndomorphismStatement
import Definitions.hex_e3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeIsoSemiabelianStatement
import Definitions.hex_18.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationFormPrimitiveStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualBaseChange
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCorrFormPullTensorForm
import Definitions.hex_0c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericIsogenyExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a7.hex_21.Thm_GlobalTheory_FinitePartTower_Agree_symm
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory.Cris (dp0)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt

theorem GlobalTheory.BadPt.adapted_comap {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {H : Type 1} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
    [Module.Finite K H] {D D₁ : Type} [AddCommGroup D] [Module K D] [Module R D] [IsScalarTower R K D]
    [AddCommGroup D₁] [Module K D₁] (E : H ≃ₗ[K] D) {β : LinearMap.BilinForm K H} {F : Submodule K H}
    {Ω : Submodule R H} {p : ℕ} {Fr : H → H} {Fr' : D → D} {W : Submodule K D} {Ω' Λ : Submodule R D} {V : D → D₁}
    {i : D → D₁} (β₁ : Function.Injective β) (β₂ : ∀ s w, β s w = -β w s) (β₃ : IsLagr β F)
    (β₄ : IsLagr β (Submodule.span K (Set.range Fr))) (hF : ∀ c, c ∈ F ↔ E c ∈ W) (hΩ : ∀ c, c ∈ Ω ↔ E c ∈ Ω')
    (f₁ : ∀ x, ∀ y ∈ F, Fr (x + y) = Fr x) (v₁ : ∀ z, E (Fr z) = Fr' (E z))
    (v₂ : ∀ (s z : H) (n : ℕ) (r : Fin n → K) (w : Fin n → H), V (E s) = ∑ l, r l • i (E (w l)) →
      β s (Fr z) = ∑ l, r l * β (w l) z ^ p)
    (a₁ : Λ.FG) (a₂ : Λ ⊓ W.restrictScalars R = Ω')
    (a₃ : ∀ x ∈ Λ, ∃ (n : ℕ) (r : Fin n → R) (y : Fin n → D), (∀ l, y l ∈ Ω') ∧
      V x = ∑ l, algebraMap R K (r l) • i (y l))
    (a₄ : Λ ⊓ (Submodule.span K (Set.range Fr')).restrictScalars R = Submodule.span R (Fr' '' (Λ : Set D)))
    (a₅ : Λ ⊔ W.restrictScalars R = LinearMap.BilinForm.dualSubmodule
      (LinearMap.compl₁₂ β E.symm.toLinearMap E.symm.toLinearMap) Ω') :
    ∃ L : Submodule R H, (∀ c, c ∈ L ↔ E c ∈ Λ) ∧ L.FG ∧ IsAdapted β F Ω L ∧
      IsAdapted β (Submodule.span K (Set.range Fr)) (Submodule.span R (Fr '' (β.dualSubmodule Ω : Set H))) L := by sorry
