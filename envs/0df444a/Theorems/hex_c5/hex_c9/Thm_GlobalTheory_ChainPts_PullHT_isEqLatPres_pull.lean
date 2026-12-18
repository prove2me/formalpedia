-- Prove2me | Theorems.hex_c5.hex_c9.Thm_GlobalTheory_ChainPts_PullHT_isEqLatPres_pull
-- name    : GlobalTheory.ChainPts.PullHT.isEqLatPres_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:44:04.344411+00:00
-- url     : https://prove2.me/theorems/c5c9c3e6-8405-5903-88d0-fee135bb91ea
-- title:
--   Pull HT: is Eq Lat Pres pull
-- statement:
--   The Pull HT construction uses the is Eq Lat Pres pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelVerticalLettersSetup.lean#L89-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalModelVerticalLettersSetup.lean#L89-L111

import Mathlib
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLeOfClosedPoint
import Definitions.hex_d0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionCoefficientsPullbackStatement
import Definitions.hex_df.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBoundStatement
import Definitions.hex_14.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalModelVerticalLettersSetup
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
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
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.PullHT
open GlobalTheory.VB (IsFrame IsVB)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B B₁ : Vert.Model O}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.ChainPts.PullHT.isEqLatPres_pull {Z : LocM.Mdl Y i₀} (g : Vert.Model.Hom B B₁) (h : B₁.X ⟶ Z.X) {r : ℕ}
    {x : Fin r → Letter Dw} {d : Bool} {P : EPres B₁ (𝓞 E)} (hP : IsEqLatPres Z h x d P) :
    IsEqLatPres Z (g.f ≫ h) x d (EPres.pull g P) := by sorry
