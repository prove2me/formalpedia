-- Prove2me | Theorems.hex_66.hex_c0.Thm_GlobalTheory_LamPr_exists_period
-- name    : GlobalTheory.LamPr.exists_period
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:40:33.712434+00:00
-- url     : https://prove2.me/theorems/66c0c881-6901-5511-a118-3bbaf0d2565f
-- title:
--   Lam Pr: exists period
-- statement:
--   The Lam Pr construction uses the exists period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRestrict.lean#L174-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRestrict.lean#L174-L233

import Mathlib
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_53.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKillsFplusDiscreteFormStatement
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFunctionalOddWeightOddPrimeStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueGalBEquivariant
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_eb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFiniteStatement
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBSuccCoeffCongStatement
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearLimitOfCompatibleFamilyStatement
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSpanEigenOfBaseChangeEigenStatement
import Definitions.hex_31.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineFunctionalEqPeriodMulStatement
import Definitions.hex_84.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZero
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_f4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeightStatement
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRestrict
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_per
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e7.hex_17.Thm_GlobalTheory_CM_FamCompare_exists_period
import Theorems.hex_ea.hex_3e.Thm_GlobalTheory_ConjPermutes_exists_period
import Theorems.hex_a4.hex_a0.Thm_GlobalTheory_HalfMax_exists_period
import Theorems.hex_a2.hex_c2.Thm_GlobalTheory_MemLoc_InvCris_exists_period
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_56.hex_5d.Thm_GlobalTheory_PELPeriod_exists_period
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LamPr
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.LamPr.exists_period [IsAlgClosure ℚ Ω] (X : Tower Ω ε) (A : ValuationSubring Ω) (j : Ω →+* Qbar l)
    (hj : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1)
    (hhol : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) (N w D : ℕ) (hl2 : l ≠ 2) (hN : 5 ≤ N)
    (hNl : Nat.Coprime N l) (hw : Odd w) (lam : (ℕ → Qbar l) →ₗ[Qbar l] Qbar l) (hfin : FinSupp lam) (C : ℝ)
    (hC : ∀ f : ℕ → Qbar l, (∀ s, ‖f s‖ ≤ 1) → ‖lam f‖ ≤ C) (ρ : R2 Ω l)
    (hρ : ∃ F : Finset Ω, ∀ s ∈ Ine (F := ℚ) A, (∀ y ∈ F, s y = y) →
      mat ρ s 1 0 = 0 ∧ mat ρ s 0 0 = algebraMap ℤ_[l] (Qbar l) ((cycZ ℚ Ω l s : ℤ_[l]) ^ (w + 1)))
    (m : ℕ) (σ : Fin m → (Fin 2 → Qbar l) →ₗ[Qbar l] (Qbar l ⊗[ℤ_[l]] X.Fn l))
    (hσ : ∀ i v, σ i v ∈ X.VB N l w (Qbar l))
    (hσg : ∀ i s v, X.galV l (Qbar l) s (σ i v) = σ i (mat ρ s *ᵥ v)) :
    ∃ (L : Qbar l ⊗[ℤ_[l]] X.Fn l →ₗ[Qbar l] ℂ_[l]) (κ : Fin m → Qbar l) (per : ℂ_[l]),
      (∀ n, ∀ b ∈ X.B N l w, ∀ φ, IsThB X A N l n b φ →
        ‖(lam (seqN D j φ) : ℂ_[l]) - L (1 ⊗ₜ[ℤ_[l]] b)‖ ≤ C * ‖((l : ℕ) : Qbar l) ^ n‖) ∧
      (∀ b ∈ X.B N l w, ‖L (1 ⊗ₜ[ℤ_[l]] b)‖ ≤ C) ∧ ‖per‖ = 1 ∧
      ∀ i v, L (σ i v) = per * ((κ i * v 1 : Qbar l) : ℂ_[l]) := by sorry
