-- Prove2me | Theorems.hex_78.hex_a7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_sign_conj_16bd90dd92e1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_sign_conj_16bd90dd92e1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:45:44.180185+00:00
-- url     : https://prove2.me/theorems/78a7ae7b-0694-5b91-99f3-bebd73b7a39c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp sign conj 16bd90dd92e1: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp sign conj 16bd90dd92e1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp sign conj 16bd90dd92e1 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp sign conj 16bd90dd92e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L177-L179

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_sign_conj_16bd90dd92e1 (A : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (Jm ε * A * Jm ε) = Jm ε * NormedSpace.exp A * Jm ε := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«exp_sign_conj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_sign_conj_16bd90dd92e1
