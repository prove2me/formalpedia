-- Prove2me | Theorems.hex_a5.hex_2b.Thm_GlobalTheory_HTGlueLie_core
-- name    : GlobalTheory.HTGlueLie.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:53:43.968764+00:00
-- url     : https://prove2.me/theorems/a52b7bf9-344b-5d9e-8cff-663dbc9edb86
-- title:
--   HTGlue Lie: core
-- statement:
--   The HTGlue Lie construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphLieConditionOfDirections.lean#L24-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphLieConditionOfDirections.lean#L24-L100

import Mathlib
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_c5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffReductionGluedFilHtObject
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationOrderStable
import Definitions.hex_0b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedPullConstMorVPull
import Definitions.hex_94.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushSubMemGlueFilIff
import Definitions.hex_7c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberHodgeSummandEqGraphCoordinatesStatement
import Definitions.hex_07.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentsMemOfSumMemDistinctEigencharactersModStatement
import Definitions.hex_fb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphLieConditionOfDirections
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_57.hex_42.Thm_GlobalTheory_AbelianBaseChange_core
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_3c.hex_d8.Thm_GlobalTheory_MinkWeylReal_core
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_17.hex_7b.Thm_GlobalTheory_SymLin_core
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_9f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_core
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
open GlobalTheory GlobalTheory.HTGlueLie
variable {k : Type} [Field k] {A₀ : Over (Sp k)} [GrpObj A₀]
set_option maxHeartbeats 4000000

theorem GlobalTheory.HTGlueLie.core (hA : IsAbelianScheme A₀) {O : Type} [CommRing O] (act : O → (A₀ ⟶ A₀)) [∀ c, IsMonHom (act c)]
    (ρ' : O →+* Module.End k (HdR A₀)) (hρ' : ∀ c h, ρ' c h = push (dp0 k) (𝟙 _) (act c) h)
    (ω : O) (r : k) {a : ℕ} (χ : Fin a → O → k) (hχ : ∀ i i', i ≠ i' → ∃ c, χ i c ≠ χ i' c)
    {d : ℕ} (hd : 0 < d) (f : Fin d → (HdR A₀ →ₗ[k] HdR A₀))
    (E' : Fin d → Submodule (TrivSqZeroExt k k)
      (Crys (divided₂ (GlobalTheory.FODef.sqZero k k)) (spMap (TrivSqZeroExt.fstHom k k k).toRingHom) A₀))
    (hE : ∀ j e, e ∈ E' j ↔ (fstC A₀ e ∈ Fil A₀ ∧ (sndC A₀ e : HdR A₀) - f j (fstC A₀ e) ∈ Fil A₀))
    (hlift : ∀ j, ∀ x ∈ Fil A₀, ∃ e ∈ E' j, fstC A₀ e = x ∧ (sndC A₀ e : HdR A₀) = f j x)
    (hstab : ∀ j c, ∀ e ∈ E' j,
      push (divided₂ (GlobalTheory.FODef.sqZero k k)) (spMap (TrivSqZeroExt.fstHom k k k).toRingHom) (act c) e ∈ E' j)
    (hlie : ∀ j e, push (divided₂ (GlobalTheory.FODef.sqZero k k)) (spMap (TrivSqZeroExt.fstHom k k k).toRingHom) (act ω) e -
        algebraMap k (TrivSqZeroExt k k) r • e ∈ E' j →
      ∃ w : Fin a → Crys (divided₂ (GlobalTheory.FODef.sqZero k k)) (spMap (TrivSqZeroExt.fstHom k k k).toRingHom) A₀,
        (∀ i c, push (divided₂ (GlobalTheory.FODef.sqZero k k)) (spMap (TrivSqZeroExt.fstHom k k k).toRingHom) (act c) (w i) -
          algebraMap k (TrivSqZeroExt k k) (χ i c) • w i ∈ E' j) ∧ e - ∑ i, w i ∈ E' j)
    (e : Crys (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) (spMap (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom) A₀)
    (he : push (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) (spMap (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom)
        (act ω) e - algebraMap k (TrivSqZeroExt k (Fin d → k)) r • e ∈ GlobalTheory.HTGlue.glueFil A₀ f) :
    ∃ w : Fin a → Crys (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k)))
        (spMap (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom) A₀,
      (∀ i c, push (divided₂ (GlobalTheory.FODef.sqZero k (Fin d → k))) (spMap (TrivSqZeroExt.fstHom k k (Fin d → k)).toRingHom)
          (act c) (w i) - algebraMap k (TrivSqZeroExt k (Fin d → k)) (χ i c) • w i ∈ GlobalTheory.HTGlue.glueFil A₀ f) ∧
        e - ∑ i, w i ∈ GlobalTheory.HTGlue.glueFil A₀ f := by sorry
