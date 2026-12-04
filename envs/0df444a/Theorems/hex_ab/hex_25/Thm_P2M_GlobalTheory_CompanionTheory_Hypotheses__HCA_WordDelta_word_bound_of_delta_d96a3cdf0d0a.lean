-- Prove2me | Theorems.hex_ab.hex_25.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordDelta_word_bound_of_delta_d96a3cdf0d0a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordDelta_word_bound_of_delta_d96a3cdf0d0a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:40.73956+00:00
-- url     : https://prove2.me/theorems/ab257657-d517-5293-8f87-2abe9aba7013
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Delta word bound of delta d96a3cdf0d0a: P2 M Global Theory Companion Theory Hypotheses  HCA Word Delta word bound of delta d96a3cdf0d0a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Delta word bound of delta d96a3cdf0d0a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Delta word bound of delta d96a3cdf0d0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/WordBoundOfDelta.lean#L57-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/WordBoundOfDelta.lean#L57-L152

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_32.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutatorStatement
import Definitions.hex_f7.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianFormLieWordGrowthStatement
import Definitions.hex_ca.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorHermitianFormGrowthStatement
import Definitions.hex_cd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LinearIndependentCoefficientNormBoundStatement
import Definitions.hex_de.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBoundStatement
import Definitions.hex_1c.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WordBoundOfDelta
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.WordDelta

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordDelta_word_bound_of_delta_d96a3cdf0d0a : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) (hc : ∀ v, ContinuousOn (fun g => π g v) G) (hQ : AlmostIsom G π) {d : ℕ} (b : Fin d → Matrix (Fin n) (Fin n) ℂ) (hb : ∀ i, b i ∈ HCSS.lieOf G) (hli : LinearIndependent ℝ b) (hsp : ∀ X ∈ HCSS.lieOf G, ∃ r : Fin d → ℝ, X = ∑ i, r i • b i) (Y : Submodule ℂ H) [FiniteDimensional ℂ Y] (hYs : ∀ y ∈ Y, IsSmoothVec G π y) (hYd : ∀ y ∈ Y, ∑ i, dRep π (b i) (dRep π (b i) y) ∈ Y), ∀ v ∈ Y, WordBound G π v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordDelta».«word_bound_of_delta» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordDelta_word_bound_of_delta_d96a3cdf0d0a
