-- Prove2me | Theorems.hex_57.hex_6e.Thm_GlobalTheory_ThK_LiftAdm_locType
-- name    : GlobalTheory.ThK.LiftAdm.locType
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:59:31.51001+00:00
-- url     : https://prove2.me/theorems/576e3075-8f0c-532d-ae7e-63a4a7a58d27
-- title:
--   Lift Adm: loc Type
-- statement:
--   The Lift Adm construction uses the loc Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTowerDescentAdaptedPlane.lean#L45-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTowerDescentAdaptedPlane.lean#L45-L102

import Mathlib
import Definitions.hex_f3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlReindex
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnity
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalRealPlaceScalingStatement
import Definitions.hex_70.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidueStatement
import Definitions.hex_b9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTowerDescentAdaptedPlane
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
open GlobalTheory.ThK.LiftConst GlobalTheory.ThK.SplitInv GlobalTheory.ThK.CoinvFin GlobalTheory.SplitUnitLift
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftAdm
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LiftAdm.locType : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    IsMatched B G X om om' R Rf → 1 ≤ G.q →
    ∀ (d₁ : ℕ) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
      (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))), H'.IsAdapted σ B G.W (sp 0) i₀ i₁ →
      (∀ i < G.p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) → ∀ c : ℂ,
      BetaZero (sp 0) H' X.α X.β ((a' : ℝ) / 2) ((a : ℝ) / 2) (Diffs B G X om om' R Rf c) →
      (∀ j < G.p, BetaZero (sp (j + 1)) (pl j) X.α X.β ((a' : ℝ) / 2) (zb a j) (Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) j)) →
      ∀ i < G.p, ∀ (v : Pl F), X.Good v → ∀ (τ : E →ₐ[F] Fv F v) (hcm : IsCMExt F E σ) (ε : F)
        (herm : ∀ k l, σ ((sp i).J l k) = algebraMap F E ε * (sp i).J k l) (hJ : IsUnit ((sp i).J.map τ).det)
        (e : Fin (a - 2 * (i + 1) + a') ≃ Fin (d₁ - 2 * i)),
        ∀ f ∈ Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) i,
          GlobalTheory.LocTypeGood.HasLocType hcm τ (sp i).J ε herm hJ e (chrW X.α τ) (chrW X.β τ) f := by sorry
