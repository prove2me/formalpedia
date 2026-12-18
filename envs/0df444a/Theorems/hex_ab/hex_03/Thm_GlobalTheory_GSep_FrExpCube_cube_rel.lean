-- Prove2me | Theorems.hex_ab.hex_03.Thm_GlobalTheory_GSep_FrExpCube_cube_rel
-- name    : GlobalTheory.GSep.FrExpCube.cube_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:53:03.244137+00:00
-- url     : https://prove2.me/theorems/ab034a7a-5182-524d-81e8-9dcab831da60
-- title:
--   Fr Exp Cube: cube rel
-- statement:
--   The Fr Exp Cube construction uses the cube rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameExponentSecondDifferenceConstantMembers.lean#L100-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameExponentSecondDifferenceConstantMembers.lean#L100-L156

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFCompEquiv
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrExp
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigTorsFrame
import Definitions.hex_64.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaFrameCubeConstantRootOfUnity
import Definitions.hex_a8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFamilyTermsEqUpToNormalisingThetaConst
import Definitions.hex_99.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramedTorsionTorusExtensionRespectCubicalStatement
import Definitions.hex_aa.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameExponentSecondDifferenceConstantMembers
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5e.hex_c5.Thm_GlobalTheory_Mum_Canon_isLB
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.UT.CoefBasic
noncomputable section
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.FrExpCube
open GlobalTheory.UT.TorsionValue GlobalTheory.Poinc.Tors GlobalTheory.Poinc.CubeConst
variable {I : Type} {X₁ : GlobalTheory.GSep.GSet} {z₁ : X₁.M.Z} {act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)}
  {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {ev : X₁.M.Z.presheaf.stalk z₁ →+* V}
  {X : Type} [AddCommGroup X] {t : X → V} {δ : I → X → X}

theorem GlobalTheory.GSep.FrExpCube.cube_rel (𝔪 : GlobalTheory.GSep.GMem X₁ z₁ act V ev X t δ) {κ : X₁.S.Gam → X₁.S.Gam → X₁.S.Gam → X₁.S.R}
    {x : X₁.S.Gam → (TFK (R := V) (FractionRing V) ⟶ 𝔪.A.A)}
    {fr : ∀ a, FrAt (x a)} (hx : ∀ a, (x a).left ≫ 𝔪.φ = spMap 𝔪.yK ≫ (X₁.ρ.pt a).left) (hfr : ∀ a, (fr a).IsGen)
    {ρ : LB.Gen (𝔪.A.L.pull (eSec 𝔪.A.A))} {hρ : ρ.IsGen} (c : CubicalStr 𝔪.A.A ⟨𝔪.A.L, ρ, 𝔪.A.isLB, hρ⟩)
    (hκ : ∀ (a a' a'' : X₁.S.Gam) (z : (TF (R := V) (FractionRing V)).left) (JA : ((TF (R := V) (FractionRing V)).left ⟶ 𝔪.A.A.left) → 𝔪.A.L.ι), Good 𝔪.A.L z JA → (@id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (cubV c (T := TFK (R := V) (FractionRing V)) z JA (x a) (x a') (x a'')) * (@id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (val (fr (a + a')) (𝟙 _) z JA) * @id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (val (fr (a + a'')) (𝟙 _) z JA) * @id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (val (fr (a' + a'')) (𝟙 _) z JA) * @id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (val (fr 0) (𝟙 _) z JA))).val = GlobalTheory.UT.cst (FractionRing V) z (𝔪.yK (κ a a' a'')) * (@id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (val (fr (a + a' + a'')) (𝟙 _) z JA) * @id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (val (fr a) (𝟙 _) z JA) * @id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (val (fr a') (𝟙 _) z JA) * @id ((TF (R := V) (FractionRing V)).left.presheaf.stalk z)ˣ (val (fr a'') (𝟙 _) z JA)).val)
    {w₀ : W0 𝔪.U.toUnifPre} (hw₀ : w₀.IsGen) {H : AddSubgroup X₁.S.Gam} {τ : X₁.S.Gam}
    {g₁ g₂ : H → GtPtF 𝔪.D.toPre (FractionRing V)} {w₁ : ∀ b, Frm 𝔪.D.toPre (FractionRing V) 1 (g₁ b).b}
    {w₂ : ∀ b, Frm 𝔪.D.toPre (FractionRing V) 1 (g₂ b).b} {v : H → FractionRing V}
    (h₁ : ∀ b, (∃ o, GtPtF.IsNsmul (X₁.S.r * X₁.S.N) (g₁ b) o ∧ o.IsZero) ∧ (w₁ b).IsGen ∧
      𝔪.Over' w₀ (g₁ b) (w₁ b) (x b) (fr b))
    (h₂ : ∀ b, (∃ o, GtPtF.IsNsmul (X₁.S.r * X₁.S.N) (g₂ b) o ∧ o.IsZero) ∧ (w₂ b).IsGen ∧
      𝔪.Over' w₀ (g₂ b) (w₂ b) (x (b + τ)) (fr (b + τ)))
    (hb : ∀ b, (g₂ b).b = (g₁ b).b)
    (hv : ∀ b z J, Good 𝔪.D.toPre.P.L z J → (val (w₂ b) (𝟙 _) z J).val = cstH z (v b) * (val (w₁ b) (𝟙 _) z J).val)
    (a a' : H) (z : (TF (R := V) (FractionRing V)).left) {JB} (hJB : Good 𝔪.D.toPre.P.L z JB) :
    cstH z (v (a + a') * v 0) * (cubV 𝔪.D.toPre.cub z JB (g₁ a).b (g₁ a').b (g₁ 0).b).val =
      cstH z (𝔪.yK (κ a a' τ) * v a * v a') := by sorry
