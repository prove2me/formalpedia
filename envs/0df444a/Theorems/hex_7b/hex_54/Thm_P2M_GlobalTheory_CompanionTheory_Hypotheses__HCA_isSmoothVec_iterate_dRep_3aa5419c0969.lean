-- Prove2me | Theorems.hex_7b.hex_54.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_isSmoothVec_iterate_dRep_3aa5419c0969
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_isSmoothVec_iterate_dRep_3aa5419c0969
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:29.821119+00:00
-- url     : https://prove2.me/theorems/7b543732-55c5-5b99-865d-2940078f5528
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA is Smooth Vec iterate d Rep 3aa5419c0969: P2 M Global Theory Companion Theory Hypotheses  HCA is Smooth Vec iterate d Rep 3aa5419c0969
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA is Smooth Vec iterate d Rep 3aa5419c0969 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA is Smooth Vec iterate d Rep 3aa5419c0969 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L107-L114

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeries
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
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_isSmoothVec_iterate_dRep_3aa5419c0969 (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {v : H}
    (hs : IsSmoothVec G π v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) (m : ℕ) :
    IsSmoothVec G π ((dRep π X)^[m] v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«isSmoothVec_iterate_dRep» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_isSmoothVec_iterate_dRep_3aa5419c0969
