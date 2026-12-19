-- Prove2me | Theorems.hex_78.hex_3b.Thm_UpperTheory_Kd_K4_mlB
-- name    : UpperTheory.Kd.K4.mlB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:17:14.422176+00:00
-- url     : https://prove2.me/theorems/783b9e59-0850-5a6f-a197-bd35bd407ea8
-- title:
--   K4: ml B
-- statement:
--   The K4 construction uses the ml B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/PushLoc.lean#L284-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/PushLoc.lean#L284-L446

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCompletionNoPrimeTorsionStatement
import Definitions.hex_3a.hex_68.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_AdicEqZeroOfMemAll
import Definitions.hex_16.hex_80.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_Bcompl
import Definitions.hex_5b.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_GaloisActionAdicClose
import Definitions.hex_1f.hex_94.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_MemAOfPow
import Definitions.hex_82.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_PushLoc
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.V.Z.Kato.Nb
open scoped Matrix MatrixGroups Topology
open UpperTheory.Kd.K4.CocycleShiftCongruenceModPower

theorem UpperTheory.Kd.K4.mlB :
    SApi → SInvApi → SBStab → SSlD → ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w : ℕ), 0 < N → ∃ c₁ : ℕ, ∀ c₀ : ℕ, c₁ ≤ c₀ →
      ∀ (A : ℕ → Type) [∀ r, CommGroup (A r)] [∀ r, Fintype (A r)] [∀ r, DecidableEq (A r)] (π : ∀ r, A (r + 1) →* A r)
        (κ : ∀ r, (Ω ≃ₐ[ℚ] Ω) →* A r) (M : ℕ → ℕ → ℕ) [∀ n r, NeZero (M n r)] (red : ∀ n r, (ZMod (M n r))ˣ →* A r) (t : ∀ (_ r : ℕ), A r)
        (z : ℕ → ℕ → (Ω ≃ₐ[ℚ] Ω) → X.Fn l) (Z : ∀ (_ r : ℕ), (Ω ≃ₐ[ℚ] Ω) → A r → X.Fn l),
      (∀ r, Function.Surjective (π r)) → (∀ r s, π r (κ (r + 1) s) = κ r s) → (∀ n r s, red n r (cycM (M n r) s)⁻¹ = κ r s) →
      (∀ n r s y, Z n r s y = GlobalTheory.KA.push (red n r) (shB X l (M n r) (z n r)) s (y * t n r)) →
      (∀ n r, TopCoc X l N w n (M n r) (z n r)) →
      (∀ n r, CohB X l N w n (κ r) (GlobalTheory.KA.push (π r) (Z n (r + 1))) (Z n r)) → (∀ n r, CohB X l N w n (κ r) (Z (n + 1) r) (Z n r)) →
      ∃ Y : ∀ r : ℕ, (Ω ≃ₐ[ℚ] Ω) → A r → X.Fn l, (∀ r s y, Y r s y ∈ X.B N l w) ∧
        (∀ r s s' y, Y r (s * s') y = Y r s y + X.galB l s (Y r s' (y * κ r s))) ∧
        (∀ r (n : ℕ) s y, ∀ᶠ s' in 𝓝 s, ∃ d ∈ X.B N l w, Y r s' y - Y r s y = (l : ℤ_[l]) ^ n • d) ∧
        (∀ r, Y r = GlobalTheory.KA.push (π r) (Y (r + 1))) ∧
        ∀ r n, ∃ bB : (Ω ≃ₐ[ℚ] Ω) → X.Fn l, (∀ σ ∈ fixMu Ω (M n r), LiftB X l N w n c₀ (z n r σ) (bB σ)) ∧
          ∃ b : A r → X.Fn l, (∀ y, b y ∈ X.B N l w) ∧ ∀ s y, ∃ d ∈ X.B N l w,
            Y r s y - (GlobalTheory.KA.push (red n r) (shB X l (M n r) bB) s (y * t n r) + (X.galB l s (b (y * κ r s)) - b y)) = (l : ℤ_[l]) ^ n • d := by sorry
