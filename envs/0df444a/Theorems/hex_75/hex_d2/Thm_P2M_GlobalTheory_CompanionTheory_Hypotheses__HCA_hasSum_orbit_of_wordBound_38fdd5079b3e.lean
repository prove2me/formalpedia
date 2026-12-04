-- Prove2me | Theorems.hex_75.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasSum_orbit_of_wordBound_38fdd5079b3e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasSum_orbit_of_wordBound_38fdd5079b3e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:03:46.692001+00:00
-- url     : https://prove2.me/theorems/75d26603-2273-5323-a2ca-9c4fdcf24025
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA has Sum orbit of word Bound 38fdd5079b3e: P2 M Global Theory Companion Theory Hypotheses  HCA has Sum orbit of word Bound 38fdd5079b3e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA has Sum orbit of word Bound 38fdd5079b3e construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA has Sum orbit of word Bound 38fdd5079b3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L166-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L166-L209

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasSum_orbit_of_wordBound_38fdd5079b3e : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) (hc : ∀ v, ContinuousOn (fun g => π g v) G) {v : H} (hs : IsSmoothVec G π v)
    (hw : WordBound G π v), ∃ r : ℝ, 0 < r ∧ ∀ X ∈ HCSS.lieOf G, mnorm X < r →
      HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • (dRep π X)^[m] v) (π (NormedSpace.exp X) v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«hasSum_orbit_of_wordBound» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasSum_orbit_of_wordBound_38fdd5079b3e
