-- Prove2me | Theorems.hex_83.hex_ec.Thm_GlobalTheory_MumCmp_Point_sv_add
-- name    : GlobalTheory.MumCmp.Point.sv_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:34:15.526132+00:00
-- url     : https://prove2.me/theorems/83ece785-8dff-59cd-841c-475af87e939f
-- title:
--   Point: sv add
-- statement:
--   The Point construction uses the sv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoPointTorusExtensionTranslate.lean#L142-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoPointTorusExtensionTranslate.lean#L142-L170

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoNormalisedRespectsLaws
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_ec.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpOfVal
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_b7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdTw
import Definitions.hex_83.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointTorusExtensionTranslate
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_70.hex_85.Thm_GlobalTheory_SecRingIso_sv_add
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_63.hex_f9.Thm_GlobalTheory_ThetaAct_sv_add
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.MumCmp GlobalTheory.MumCmp.Point
open GlobalTheory.LamBiext GlobalTheory.LamRigid GlobalTheory.PolDeg
variable {R : Type} [CommRing R] [IsDomain R]
variable {D₀ D : DegPre R} {β : D₀.P.A ⟶ D.P.A} {b : 𝟙_ (Over (Sp R)) ⟶ D.P.A} [IsMonHom β]
variable {xe : D₀.X ≃+ D.X} {w : LB.Iso D₀.P.L (LB.LinComb D.P.L (twφ D₀ D β b) twε)}
  {z : (TK R).left} {J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι} {J' : ((TK R).left ⟶ D₀.P.A.left) → D₀.P.L.ι}

theorem GlobalTheory.MumCmp.Point.sv_add (hB₀ : D₀.TauBimult) (hB : D.TauBimult) (hc : ∀ χ, D₀.c χ ≫ β = D.c (xe χ)) (hw : w.IsGen)
    {wΛ : LB.Iso (abelian₂ D₀.P.A D₀.P.L) ((abelian₂ D.P.A D.P.L).pull
      (lift (fst D₀.P.A D₀.P.A ≫ β) (snd D₀.P.A D₀.P.A ≫ β) : G2 D₀.P.A ⟶ G2 D.P.A).left)} (hΛ : wΛ.IsGen)
    (hJ : Good D.P.L z J) (hJ' : Good D₀.P.L z J')
    (hτ : ∀ a a' : D₀.X, val (D₀.tau a a') (𝟙 _) z J' =
      lamVal wΛ (lift (toUnit (TK R) ≫ D₀.c a) (toUnit (TK R) ≫ D₀.c a')).left z J J' *
        val (D.tau (xe a) (xe a')) (𝟙 _) z J)
    (hn : wv w (1 : TK R ⟶ D₀.P.A).left z J J' * val D₀.rig (toUnit (TK R)).left z J' =
      val D.rig (toUnit (TK R)).left z J) (χ χ' : D₀.X) :
    sv xe w (χ + χ') z J J' *
        cubV D.cub z J (toUnit (TK R) ≫ D.c (xe χ)) (toUnit (TK R) ≫ D.c (xe χ')) (toUnit (TK R) ≫ b) =
      sv xe w χ z J J' * sv xe w χ' z J J' := by sorry
