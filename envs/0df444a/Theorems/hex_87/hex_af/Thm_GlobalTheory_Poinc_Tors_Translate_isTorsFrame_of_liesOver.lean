-- Prove2me | Theorems.hex_87.hex_af.Thm_GlobalTheory_Poinc_Tors_Translate_isTorsFrame_of_liesOver
-- name    : GlobalTheory.Poinc.Tors.Translate.isTorsFrame_of_liesOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:45:20.236795+00:00
-- url     : https://prove2.me/theorems/87af9db0-6a80-579b-bad4-41592bc4ce55
-- title:
--   Translate: is Tors Frame of lies Over
-- statement:
--   The Translate construction uses the is Tors Frame of lies Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTranslateLiesOverProductTorsionFra.lean#L146-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTranslateLiesOverProductTorsionFra.lean#L146-L230

import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_73.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QkToAkULevelField
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTranslateLiesOverProductTorsionFra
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
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.Translate
open GlobalTheory.UT.CoefBasic GlobalTheory.AdicSum GlobalTheory.Poinc.Tors.AnyField GlobalTheory.Poinc.Tors.ValPair
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.Poinc.Tors.Translate.isTorsFrame_of_liesOver [CharZero R] (hB : AdmBase R I) (hG : IsSemiAbelian G) (U : Unif I D A G)
    {w₀ : W0 U.toUnifPre} (hw₀ : w₀.IsGen) {ρ : LB.Gen (A.L.pull (eSec A.A))} (hρ : ρ.IsGen) {n : ℕ} (hn : 1 ≤ n)
    {g₁ g₀ g₂ o : GtPtF D.toPre F} (ho : GtPtF.IsNsmul n g₁ o) {w₁ : Frm D.toPre F 1 g₁.b} (hw₁ : w₁.IsGen)
    {x₁ x₂ : TFK (R := R) F ⟶ A.A} {e₁ : FrAt x₁} (he₁ : IsTorsFrame A ρ n x₁ e₁)
    (H₁ : LiesOver U.toUnifPre w₀ g₁ w₁ x₁ e₁) {χ : Multiplicative D.toPre.X →* Fˣ} (hχ : χ ^ n = 1) (ht : IsTor χ g₀)
    (hadd : g₁.IsAdd g₀ g₂) {w₂ : Frm D.toPre F 1 g₂.b} (hw₂ : w₂.IsGen)
    (hww : ∀ z J, Good D.toPre.P.L z J → val w₂ (𝟙 _) z J = val w₁ (𝟙 _) z J) (hx₂ : x₂ ^ n = 1) {e₂ : FrAt x₂}
    (he₂ : e₂.IsGen) (H₂ : LiesOver U.toUnifPre w₀ g₂ w₂ x₂ e₂) : IsTorsFrame A ρ n x₂ e₂ := by sorry
