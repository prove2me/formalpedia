-- Prove2me | Theorems.hex_8f.hex_78.Thm_GlobalTheory_KernelTower_constantTerm_kernel
-- name    : GlobalTheory.KernelTower.constantTerm_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:46:33.130031+00:00
-- url     : https://prove2.me/theorems/8f78ee36-2ad7-5063-9a57-58eccda7bcc3
-- title:
--   Kernel Tower: constant Term kernel
-- statement:
--   The Kernel Tower construction uses the constant Term kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairHypPlaneAdaptedLift.lean#L24-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairHypPlaneAdaptedLift.lean#L24-L168

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_b1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDimensionStatement
import Definitions.hex_d0.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirstStatement
import Definitions.hex_1d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSecondStatement
import Definitions.hex_ab.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentThird
import Definitions.hex_98.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFourthStatement
import Definitions.hex_08.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFifthStatement
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSixthStatement
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentSeventhStatement
import Definitions.hex_26.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentEighthStatement
import Definitions.hex_bf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairHypPlaneAdaptedLift
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.KernelTower

theorem GlobalTheory.KernelTower.constantTerm_kernel : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B W W₁ i₀ i₁ →
    ∀ (d₂ : ℕ) (H : Plane E n d₂), (d₂ + 2 = n ∧ form σ X.J H.x H.x = 0 ∧ form σ X.J H.y H.y = 0 ∧ form σ X.J H.x H.y = 1 ∧
        (∀ u, form σ X.J (H.ι *ᵥ u) H.x = 0 ∧ form σ X.J (H.ι *ᵥ u) H.y = 0) ∧ Function.Injective H.ι.mulVec) →
    ∀ (V₁ : Spc F E d₂) (M₁ : Model σ V₁ W) (e : Fn F n d →ₗ[ℂ] Fn F d₂ d),
      V₁.J = H.ιᵀ * X.J * H.ι.map σ → M₁.IsGood B.ψ → IsEv B M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e →
    ∃ C₀ : ℂ, ∀ Φ ∈ schA F (Fin n × Fin d), ∀ g : UA σ X.J,
      ∃ (T : UA σ W.J → ℂ) (γ : {w : Fin d → E // w ≠ 0 ∧ form σ W.J w w = 0} → UA σ W.J),
        Continuous T ∧ (∀ u ∈ unip σ W H', ∀ h, T (u * h) = T h) ∧
        (∀ p ∈ ratU σ W.J, mat p *ᵥ incV F H'.x = incV F H'.x → ∀ h, T (p * h) = T h) ∧
        (∀ w, γ w ∈ ratU σ W.J ∧ mat (γ w) *ᵥ incV F w.1 = incV F H'.x) ∧
        (∀ h, Summable fun w => ‖T (γ w * h)‖) ∧ (∃ (C : ℝ) (k : ℕ), ∀ h, ∑' w, ‖T (γ w * h)‖ ≤ C * (qht h : ℝ) ^ k) ∧
        ∀ (μN : Measure (unip σ X H)) (𝓕N : Set (unip σ X H)), μN.IsHaarMeasure →
          IsFundamentalDomain ((ratU σ X.J).subgroupOf (unip σ X H)) 𝓕N μN → μN 𝓕N = 1 →
          ∀ h, ∫ u in 𝓕N, theta om Φ (u.1 * g) h ∂μN = C₀ * thetaSum F (e (om (g, h) Φ)) + ∑' w, T (γ w * h) := by sorry
