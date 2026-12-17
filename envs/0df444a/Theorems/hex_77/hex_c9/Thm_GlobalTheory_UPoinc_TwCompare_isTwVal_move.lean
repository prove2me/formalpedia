-- Prove2me | Theorems.hex_77.hex_c9.Thm_GlobalTheory_UPoinc_TwCompare_isTwVal_move
-- name    : GlobalTheory.UPoinc.TwCompare.isTwVal_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:01:20.109216+00:00
-- url     : https://prove2.me/theorems/77c93e05-ada0-545b-8dbf-417ee22600e5
-- title:
--   Tw Compare: is Tw Val move
-- statement:
--   The Tw Compare construction uses the is Tw Val move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueEqRootMulThetaOperatorValue.lean#L52-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueEqRootMulThetaOperatorValue.lean#L52-L115

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermute
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueEqRootMulThetaOperatorValue
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.TwCompare
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {P : PolAV S} {P₀ : PolAV S'} {a : P₀.A.left ⟶ P.A.left}
  (hp : IsGrpPullback P₀.A P.A f a) {w : LB.Iso P₀.L (P.L.pull a)} (hw : w.IsGen)
include hw

theorem GlobalTheory.UPoinc.TwCompare.isTwVal_move {T T₀ : Over S} {T' : Over S'} {σ : T'.left ⟶ T.left} (hσ : σ ≫ T.hom = T'.hom ≫ f)
    {β : T ⟶ T₀} {g : T'.left ⟶ T₀.left} (hg : g ≫ T₀.hom = T'.hom ≫ f) (hβ : σ ≫ β.left = g)
    {θ : LB.Sec (LPow P.A P.L 1 T₀)} {θ₁ : LB.Sec (LPow P₀.A P₀.L 1 T')} (hθ : SecRel hp g hg w θ₁ θ)
    {z₀ : T₀ ⟶ P.A} {y : T' ⟶ P₀.A} {τ τ₁}
    (hτ : GenThrough w (fun _ : Fin 1 => y.left) (fun _ : Fin 1 => z₀.left) (fun _ => 1) τ₁ τ g)
    {N m : ℕ} {X H : T' ⟶ P₀.A} {x h : T ⟶ P.A} (hN : X ^ N = 1) (hx : σ ≫ x.left = X.left ≫ a)
    (hh : σ ≫ h.left = H.left ≫ a) (hy : H ^ m = y) {v : Γ(T.left, ⊤)} (E : IsTwVal P N m θ τ β x h v) :
    ∃ (α : LB.Gen (LB.LinComb P₀.L (K := Fin 2) ![(snd T' P₀.A).left, (snd T' P₀.A ^ m).left] ![(N : ℤ), -1]))
      (U : ThetaGrp P₀.A P₀.L N T'), α.IsGen ∧ SymLift P₀.A P₀.L N N X U ∧ ∀ (z : T'.left) J, Good P₀.L z J →
        gs σ z ⊤ v * (val α (ptSecT P₀.A H).left z J * val τ₁ (𝟙 _) z J).val =
          (tval U (ptSecT P₀.A H).left z J).val * ((val α (ptSecT P₀.A (X * H)).left z J).val *
            VVRank.sv P₀.A θ₁ (ptSecT P₀.A ((X * H) ^ m)).left z J) := by sorry
