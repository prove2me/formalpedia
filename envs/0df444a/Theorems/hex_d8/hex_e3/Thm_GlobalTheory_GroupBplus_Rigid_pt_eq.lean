-- Prove2me | Theorems.hex_d8.hex_e3.Thm_GlobalTheory_GroupBplus_Rigid_pt_eq
-- name    : GlobalTheory.GroupBplus.Rigid.pt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:27.320082+00:00
-- url     : https://prove2.me/theorems/d8e372bf-3ea5-5877-9342-06a2fb257ac3
-- title:
--   Rigid: pt eq
-- statement:
--   The Rigid construction uses the pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleExtensionUniqueness.lean#L446-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleExtensionUniqueness.lean#L446-L480

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_4b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniqueness
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_EtaVal_Fib_SecTie_pt_eq
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_FrameLift_pt_eq
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_a9.hex_ad.Thm_GlobalTheory_WeightGen_pt_eq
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq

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
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Rigid
variable {p : ℕ} [Fact p.Prime] {La : Type} [AddCommGroup La]
  {R S K : Type} [CommRing R] [CommRing S] [Field K] [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
  [IsDomain S] [IsIntegrallyClosed S] [IsAlgClosed K] [IsFractionRing S K]
  {Z : Scheme.{0}} {T : Over Z} [GrpObj T] {T₁ : Over (Sp R)} [GrpObj T₁] {T₂ : Over (Sp S)} [GrpObj T₂]
  {T₀ : Over (Sp K)} [GrpObj T₀] {f₁ : Sp R ⟶ Z} {f₂ : Sp S ⟶ Z} {f₀ : Sp K ⟶ Z}
  {φ₁ : T₁.left ⟶ T.left} {φ₂ : T₂.left ⟶ T.left} {φ₀ : T₀.left ⟶ T.left}
  {G₁ : PDivGroup p R} {G₂ : PDivGroup p S} {G₀ : PDivGroup p K}
  {θ₁ : TorsionMap T₁ G₁} {θ₂ : TorsionMap T₂ G₂} {θ₀ : TorsionMap T₀ G₀}
  {τ₁ : La →+ G₁.Tate} {τ₂ : La →+ G₂.Tate} {τ₀ : La →+ G₀.Tate}
  (h₁ : IsGrpPullback T₁ T f₁ φ₁) (h₂ : IsGrpPullback T₂ T f₂ φ₂) (h₀ : IsGrpPullback T₀ T f₀ φ₀)
  (hf₁ : spMap (algebraMap R S) ≫ f₁ = f₂) (hf₂ : spMap (algebraMap S K) ≫ f₂ = f₀)
  {s₁ : SemiHom (algebraMap R K) G₀ G₁} {s₂ : SemiHom (algebraMap S K) G₀ G₂}
  (l₁ : Link φ₁ θ₁ τ₁ φ₀ θ₀ τ₀ s₁) (l₂ : Link φ₂ θ₂ τ₂ φ₀ θ₀ τ₀ s₂)
  (hs₁ : ∀ n, Function.Bijective (s₁.lift.app n)) (hs₂ : ∀ n, Function.Bijective (s₂.lift.app n))
omit [IsIntegrallyClosed S] [IsAlgClosed K]
include h₁ h₂ h₀ hf₁ hf₂ l₁ l₂

theorem GlobalTheory.GroupBplus.Rigid.pt_eq [IsCommMonObj T₂] (hT : IsSemiAbelian T₂) (n : ℕ) (a : G₁.A n) (a' : G₂.A n) (ha : s₂.app n a' = s₁.app n a)
    (B : Type) [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] (z : Tors T₁ (p ^ n) B) (z' : Tors T₂ (p ^ n) B)
    (hz : z.1.left ≫ φ₁ = z'.1.left ≫ φ₂) : θ₁.pt n B z a = θ₂.pt n B z' a' := by sorry
