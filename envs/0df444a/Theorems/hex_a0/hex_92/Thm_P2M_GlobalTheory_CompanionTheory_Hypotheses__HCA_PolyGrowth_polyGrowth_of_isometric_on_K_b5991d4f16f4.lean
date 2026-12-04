-- Prove2me | Theorems.hex_a0.hex_92.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_polyGrowth_of_isometric_on_K_b5991d4f16f4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_polyGrowth_of_isometric_on_K_b5991d4f16f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:06:00.3822+00:00
-- url     : https://prove2.me/theorems/a092e9bd-fe56-593f-9808-23790a9d6ab4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth poly Growth of isometric on K b5991d4f16f4: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth poly Growth of isometric on
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth poly Growth of isometric on K b5991d4f16f4 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth poly Growth of isometric on K b5991d4f16f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L221-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L221-L284

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_polyGrowth_of_isometric_on_K_b5991d4f16f4 : ∀ {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hrep : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π) (hc : ∀ v, ContinuousOn (fun g => π g v) (UJset ε))
    (hK : ∀ k ∈ Kset ε, ∀ v, ‖π k v‖ = ‖v‖),
    ∃ C b : ℝ, 0 < C ∧ 0 ≤ b ∧ ∀ g ∈ UJset ε, ∀ x, ‖π g x‖ ≤ C * wt g ^ b * ‖x‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«polyGrowth_of_isometric_on_K» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_polyGrowth_of_isometric_on_K_b5991d4f16f4
