-- Prove2me | Theorems.hex_9d.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_realSum_ad94d0ae6d6b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_realSum_ad94d0ae6d6b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:01.767682+00:00
-- url     : https://prove2.me/theorems/9d57021b-f28a-5a79-8d09-426ce1ae2ef0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA d Rep real Sum ad94d0ae6d6b: P2 M Global Theory Companion Theory Hypotheses  HCA d Rep real Sum ad94d0ae6d6b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA d Rep real Sum ad94d0ae6d6b construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA d Rep real Sum ad94d0ae6d6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SumSquaresComm.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SumSquaresComm.lean#L17-L32

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_d1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugationStatement
import Definitions.hex_91.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SumSquaresComm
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_realSum_ad94d0ae6d6b {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G)
    (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {u : H} (hu : IsSmoothVec G π u) {ι : Type} (s : Finset ι)
    (c : ι → ℝ) (a : ι → Matrix (Fin n) (Fin n) ℂ) (ha : ∀ l, a l ∈ HCSS.lieOf G)
    (h0 : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ HCSS.lieOf G) :
    (∑ l ∈ s, c l • a l) ∈ HCSS.lieOf G ∧
      dRep π (∑ l ∈ s, c l • a l) u = ∑ l ∈ s, c l • dRep π (a l) u := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«dRep_realSum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_realSum_ad94d0ae6d6b
