-- Prove2me | Theorems.hex_ca.hex_31.Thm_GlobalTheory_UInj_monomials_eq
-- name    : GlobalTheory.UInj.monomials_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:51:34.731802+00:00
-- url     : https://prove2.me/theorems/ca31c5e2-d6a9-5459-ac38-779e631a5884
-- title:
--   UInj: monomials eq
-- statement:
--   The UInj construction uses the monomials eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalInjectionsAgreeCanonicalFamilyCoordinates.lean#L99-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalInjectionsAgreeCanonicalFamilyCoordinates.lean#L99-L127

import Mathlib
import Definitions.hex_45.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnTorusComp
import Definitions.hex_fc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalLatticeIdentificationEqId
import Definitions.hex_8b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothConeSumGeneratorsEqOfCommonInteriorPoint
import Definitions.hex_40.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalCoordsEqOfMatchingData
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointPairsLowerBase
import Definitions.hex_57.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCDvrTwoEmbeddings
import Definitions.hex_fc.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseOfPullbackInjectiveDomains
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodPartMemTautologicalPointTorsionStatement
import Definitions.hex_a5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalPointTransportFieldMapStatement
import Definitions.hex_f7.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalBaseMatchingMonomialsRatioUnitStatement
import Definitions.hex_3b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationDataNsmulRescaleKeepsLawsStatement
import Definitions.hex_3a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseInjectionsAgreeStatement
import Definitions.hex_32.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalBaseNsmulDegenerationDataStatement
import Definitions.hex_14.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromTautBaseOfRescaledPullbackMonomialStatement
import Definitions.hex_b3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfMumfordBundleTorsionPresentationsStatement
import Definitions.hex_6d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfProdZpowEqBalancedFormsBasisStatement
import Definitions.hex_3c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInjectionsAgreeCanonicalFamilyCoordinates
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon GlobalTheory.PolDeg GlobalTheory.TInj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.UInj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.UInj.monomials_eq {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W) {I : Type} [Fintype I] (ε : I → LinearMap.BilinForm ℤ (Fin T.r → ℤ)) (n : ℕ) (V : Type) [CommRing V] [IsDomain V] (ω : W →+* V) (D₁ D₂ : DegPre V) (s₁ : I → V) (e₁ : D₁.X ≃+ (Fin T.r → ℤ)) (β₁ : D₁.P.A.left ⟶ T.B.left) (ββ₁ : (G2 D₁.P.A).left ⟶ (G2 T.B).left) (w₁ : LB.Iso (abelian₂ D₁.P.A D₁.P.L) ((abelian₂ T.B T.M.L).pull ββ₁)) (s₂ : I → V) (e₂ : D₂.X ≃+ (Fin T.r → ℤ)) (β₂ : D₂.P.A.left ⟶ T.B.left) (ββ₂ : (G2 D₂.P.A).left ⟶ (G2 T.B).left) (w₂ : LB.Iso (abelian₂ D₂.P.A D₂.P.L) ((abelian₂ T.B T.M.L).pull ββ₂)) (b : D₁.P.A ⟶ D₂.P.A) (φ : D₁.X ≃+ D₂.X) (F : Type) [Field F] [Algebra (FractionRing V) F] : 1 ≤ n → D₁.TauBimult → D₂.TauBimult → From T ω s₁ ε n D₁ e₁ β₁ ββ₁ w₁ → From T ω s₂ ε n D₂ e₂ β₂ ββ₂ w₂ → Match D₁ D₂ b φ F → (∀ y, e₂ (φ y) = e₁ y) → b.left ≫ β₂ = β₁ → (∀ a : Fin T.r → ℤ, ∃ (p₁ : QkPt D₁ F n) (p₂ : QkPt D₂ F n), p₁.y = e₁.symm a ∧ TautPt T ω s₁ ε n D₁ e₁ β₁ ββ₁ w₁ F a p₁.g ∧ p₂.y = e₂.symm a ∧ TautPt T ω s₂ ε n D₂ e₂ β₂ ββ₂ w₂ F a p₂.g ∧ QImg b φ p₁ p₂) → ∀ c a : Fin T.r → ℤ, ∏ i, algebraMap (FractionRing V) F (algebraMap V (FractionRing V) (s₁ i)) ^ ε i c a = ∏ i, algebraMap (FractionRing V) F (algebraMap V (FractionRing V) (s₂ i)) ^ ε i c a := by sorry
