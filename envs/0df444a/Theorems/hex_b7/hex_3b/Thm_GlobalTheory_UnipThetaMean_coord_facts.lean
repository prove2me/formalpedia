-- Prove2me | Theorems.hex_b7.hex_3b.Thm_GlobalTheory_UnipThetaMean_coord_facts
-- name    : GlobalTheory.UnipThetaMean.coord_facts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:29:15.633748+00:00
-- url     : https://prove2.me/theorems/b73be97b-e7fb-5f9e-a247-c77989894f49
-- title:
--   Unip Theta Mean: coord facts
-- statement:
--   The Unip Theta Mean construction uses the coord facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneThetaIntegral.lean#L447-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneThetaIntegral.lean#L447-L528

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneCompatible
import Definitions.hex_d8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalArchimedeanFactor
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_0d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermThetaSumSchrLin
import Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanEqMeanConstTerm
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHomeomorphHeisenberg
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_df.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroSchwartzBruhatMap
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_01.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaIntegral
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.UnipThetaMean
open GlobalTheory.LeviModulus GlobalTheory.UnipMass GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipThetaMean.coord_facts {n d₂ : ℕ} (X : Spc F E n) (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (X.J j i) = X.J i j)
    (H : Plane E n d₂) (hxx : form σ X.J H.x H.x = 0) (hxy : form σ X.J H.x H.y = 1)
    (horth : ∀ u, form σ X.J (H.ι *ᵥ u) H.x = 0 ∧ form σ X.J (H.ι *ᵥ u) H.y = 0)
    (J₁ : Matrix (Fin d₂) (Fin d₂) E) (hJ₁ : H.ιᵀ * X.J * H.ι.map σ = J₁) (hd : J₁.det ≠ 0)
    (vf : unip σ X H → (Fin d₂ → AE F E))
    (hvf : ∀ u, ∃ a : AE F E, mat u.1⁻¹ *ᵥ incV F H.y = incV F H.y + incM F H.ι *ᵥ vf u + a • incV F H.x) :
    (∀ u v, vf (u * v) = vf u + vf v) ∧ Continuous vf ∧ Function.Surjective vf ∧
      ∀ γ ∈ (ratU σ X.J).subgroupOf (unip σ X H), vf γ ∈ Set.range (incV F : (Fin d₂ → E) → Fin d₂ → AE F E) := by sorry
