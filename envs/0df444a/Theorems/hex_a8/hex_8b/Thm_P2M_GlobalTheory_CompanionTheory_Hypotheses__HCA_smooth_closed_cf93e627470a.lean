-- Prove2me | Theorems.hex_a8.hex_8b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_smooth_closed_cf93e627470a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_smooth_closed_cf93e627470a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:47.951634+00:00
-- url     : https://prove2.me/theorems/a88ba840-429c-5b5b-a038-14130a0d65ad
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA smooth closed cf93e627470a: P2 M Global Theory Companion Theory Hypotheses  HCA smooth closed cf93e627470a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA smooth closed cf93e627470a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA smooth closed cf93e627470a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorsInvariantSubspace.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorsInvariantSubspace.lean#L22-L41

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_dc.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspace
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_smooth_closed_cf93e627470a : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hrep : Formalism.QuantumDeterminants.IsCRepOn G π),
    (∀ u v : H, IsSmoothVec G π u → IsSmoothVec G π v → IsSmoothVec G π (u + v)) ∧
    (∀ (c : ℂ) (v : H), IsSmoothVec G π v → IsSmoothVec G π (c • v)) ∧
    (∀ g ∈ G, ∀ v : H, IsSmoothVec G π v → IsSmoothVec G π (π g v)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«smooth_closed» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_smooth_closed_cf93e627470a
