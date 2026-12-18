-- Prove2me | Theorems.hex_a5.hex_8e.Thm_GlobalTheory_TInj_two_unif_match
-- name    : GlobalTheory.TInj.two_unif_match
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:29.561662+00:00
-- url     : https://prove2.me/theorems/a58ea148-30bc-5624-9a23-15ec933700eb
-- title:
--   TInj: two unif match
-- statement:
--   The TInj construction uses the two unif match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoTraitUniformisationsMatchingData.lean#L49-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoTraitUniformisationsMatchingData.lean#L49-L96

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_8b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisedGroupsSameSiegelFibreStatement
import Definitions.hex_09.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoGenericFibreExtendsUniformisedGrStatement
import Definitions.hex_21.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupIsoAbelianPartCharacterIsosStatement
import Definitions.hex_df.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPairImageLatticePartEqOfMatchStatement
import Definitions.hex_96.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfPairExistsTorsionInjectiveUpToEquiStatement
import Definitions.hex_2d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoAlongHomsDescendsAbelianPartStatement
import Definitions.hex_45.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharacters
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitTorsionPointMapCommutesCharInjectiveHom
import Definitions.hex_ba.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomTorsionCompatiblePeriodsLattices
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoTraitUniformisationsMatchingData
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj
open GlobalTheory.CechPic GlobalTheory.ZH.EndoExtend
noncomputable section
open GlobalTheory GlobalTheory.TInj
set_option maxHeartbeats 1000000

theorem GlobalTheory.TInj.two_unif_match : ∀ {X : Scheme.{0}} {g n : ℕ} {B : Type} [CommRing B] {ζ : B} {sX : X ⟶ Sp B} (c : SiegPre g n ζ sX) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V], IsAdicComplete (maximalIdeal V) V → ∀ (D₁ : DegData V (maximalIdeal V)) (A₁ : PolAV (Sp (FractionRing V))) (G₁ : Over (Sp V)) [GrpObj G₁] [IsCommMonObj G₁] (U₁ : Unif (maximalIdeal V) D₁ A₁ G₁) (D₂ : DegData V (maximalIdeal V)) (A₂ : PolAV (Sp (FractionRing V))) (G₂ : Over (Sp V)) [GrpObj G₂] [IsCommMonObj G₂] (U₂ : Unif (maximalIdeal V) D₂ A₂ G₂), IsSemiAbelian G₁ → IsSemiAbelian G₂ → ∀ (y : Sp (FractionRing V) ⟶ X) (α₁ : A₁.A.left ⟶ c.A.left) (α₂ : A₂.A.left ⟶ c.A.left), OverPt c A₁ y α₁ → OverPt c A₂ y α₂ → ∃ (b : D₁.toPre.P.A ⟶ D₂.toPre.P.A) (φ : D₁.toPre.X ≃+ D₂.toPre.X), Match D₁.toPre D₂.toPre b φ (AlgebraicClosure (FractionRing V)) ∧ ∀ k : ℕ, 1 ≤ k → ∀ (p₁ : QkPt D₁.toPre (AlgebraicClosure (FractionRing V)) k) (p₂ : QkPt D₂.toPre (AlgebraicClosure (FractionRing V)) k) (x₁ : TFK (R := V) (AlgebraicClosure (FractionRing V)) ⟶ A₁.A) (x₂ : TFK (R := V) (AlgebraicClosure (FractionRing V)) ⟶ A₂.A), QkToAkU U₁.toUnifPre (AlgebraicClosure (FractionRing V)) k p₁ x₁ → QkToAkU U₂.toUnifPre (AlgebraicClosure (FractionRing V)) k p₂ x₂ → x₁.left ≫ α₁ = x₂.left ≫ α₂ → QImg b φ p₁ p₂ := by sorry
