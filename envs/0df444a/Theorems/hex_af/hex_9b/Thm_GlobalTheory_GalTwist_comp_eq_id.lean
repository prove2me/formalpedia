-- Prove2me | Theorems.hex_af.hex_9b.Thm_GlobalTheory_GalTwist_comp_eq_id
-- name    : GlobalTheory.GalTwist.comp_eq_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:53:59.917673+00:00
-- url     : https://prove2.me/theorems/af9bef67-e952-505b-b2e7-a12589ede175
-- title:
--   Gal Twist: comp eq id
-- statement:
--   The Gal Twist construction uses the comp eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTwistCompatibleModel.lean#L336-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisTwistCompatibleModel.lean#L336-L389

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_19.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMapsStatement
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_03.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsTransitionUnique
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaInvolutionRealPlacePairs
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTwistCompatibleModel
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_9e.Thm_GlobalTheory_KernelYoneda_comp_eq_id
import Theorems.hex_c3.hex_df.Thm_GlobalTheory_LevActs_comp_eq_id
import Theorems.hex_82.hex_4d.Thm_GlobalTheory_LiftAut_comp_eq_id
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GalTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Level H} (Xo : Moduli D l) (c : Coeff l)

theorem GlobalTheory.GalTwist.comp_eq_id
    (oF : Obj D l (baseKA l) (pullback.fst Xo.s (spMap (IntermediateField.inclusion c.le).toRingHom) ≫ Xo.s))
    (m0 : ObjMap oF Xo.univ (pullback.fst _ _))
    {τ τ' : 𝓞 E ≃+* 𝓞 E} (hτ : τ H.w0 = H.w0) (hτ' : τ' H.w0 = H.w0) (e : ∀ a, τ (τ' a) = a)
    {f f' : ℕ → D.La → D.La} (hf : IsSemiIso D τ f) (hf' : IsSemiIso D τ' f')
    (hinv : ∀ n, 0 < n → ∀ a, D.ModN n (f n (f' n a) - a))
    {r₁ r₂ : Xo.XF c ⟶ Xo.XF c} (k₁ : ObjMap (objTw oF τ hτ f hf) oF r₁) (k₂ : ObjMap (objTw oF τ' hτ' f' hf') oF r₂)
    (h₁ : r₁ ≫ pullback.snd _ _ = pullback.snd _ _) (h₂ : r₂ ≫ pullback.snd _ _ = pullback.snd _ _) :
    r₁ ≫ r₂ = 𝟙 _ := by sorry
