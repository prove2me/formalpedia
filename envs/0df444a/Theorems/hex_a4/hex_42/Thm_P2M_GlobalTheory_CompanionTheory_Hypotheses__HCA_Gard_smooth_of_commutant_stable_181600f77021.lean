-- Prove2me | Theorems.hex_a4.hex_42.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_smooth_of_commutant_stable_181600f77021
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_smooth_of_commutant_stable_181600f77021
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:03:04.752908+00:00
-- url     : https://prove2.me/theorems/a442f640-3d50-5022-b592-336de4553d73
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Gard smooth of commutant stable 181600f77021: P2 M Global Theory Companion Theory Hypotheses  HCA Gard smooth of commutant stable 181600f77021
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Gard smooth of commutant stable 181600f77021 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Gard smooth of commutant stable 181600f77021 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L148-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SpecialLinearMulApplyZeroZero.lean#L148-L201

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open MeasureTheory Topology Set Filter CompanionTheory.D.gk.admitted.Gard
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Gard
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
variable {hG : IsLinRed G} {hcl : IsClosed G}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_smooth_of_commutant_stable_181600f77021 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hcl : IsClosed G)
    (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) (hc : ∀ v, ContinuousOn (fun g => π g v) G)
    (hK : ∀ k ∈ maxCpt G, ∀ v, ‖π k v‖ = ‖v‖) (Y : Submodule ℂ H) [FiniteDimensional ℂ Y]
    (hY : ∀ T : H →L[ℂ] H, (∀ k ∈ maxCpt G, ∀ u, T (π k u) = π k (T u)) → ∀ y ∈ Y, T y ∈ Y) :
    ∀ v ∈ Y, IsSmoothVec G π v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Gard».«smooth_of_commutant_stable» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_smooth_of_commutant_stable_181600f77021
