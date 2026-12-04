-- Prove2me | Theorems.hex_d9.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_exists_stable_5ce32af2852e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_exists_stable_5ce32af2852e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:06.718758+00:00
-- url     : https://prove2.me/theorems/d9082660-2ccb-5f17-ad9e-638791138332
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA admitted exists stable 5ce32af2852e: P2 M Global Theory Companion Theory Hypotheses  HCA admitted exists stable 5ce32af2852e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA admitted exists stable 5ce32af2852e construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA admitted exists stable 5ce32af2852e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SecondCountableGrp.lean#L123-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SecondCountableGrp.lean#L123-L180

import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_9c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SecondCountableGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open MeasureTheory CompanionTheory.D.gk.admitted
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.admitted
variable {n : ℕ}
variable {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_exists_stable_5ce32af2852e [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hI : ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ g ∈ G, ∃ k ∈ maxCpt G, ∃ s ∈ G, g = k * s ∧ (Uᴴ * s * U).BlockTriangular id)
    (hσ : IsURepOn G σ) (hirr : IsIrredOn G σ) (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS : IsKStable G σ S)
    (v : H) (hv : v ∈ S) :
    ∃ Y : Submodule ℂ H, FiniteDimensional ℂ Y ∧ v ∈ Y ∧
      ∀ T : H →L[ℂ] H, (∀ k ∈ maxCpt G, ∀ u, T (σ k u) = σ k (T u)) → ∀ y ∈ Y, T y ∈ Y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«admitted».«exists_stable» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_exists_stable_5ce32af2852e
