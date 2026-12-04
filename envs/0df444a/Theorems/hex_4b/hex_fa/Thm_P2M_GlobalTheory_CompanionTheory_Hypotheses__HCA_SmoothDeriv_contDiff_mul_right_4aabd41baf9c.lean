-- Prove2me | Theorems.hex_4b.hex_fa.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_contDiff_mul_right_4aabd41baf9c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_contDiff_mul_right_4aabd41baf9c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:03:54.483551+00:00
-- url     : https://prove2.me/theorems/4bfa0ad6-e5b1-5a94-af20-4558aded1364
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv cont Diff mul right 4aabd41baf9c: P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv cont Diff mul right 4aabd41baf9c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv cont Diff mul right 4aabd41baf9c construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Smooth Deriv cont Diff mul right 4aabd41baf9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionOfSmoothVector.lean#L28-L37

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.SmoothDeriv
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_contDiff_mul_right_4aabd41baf9c (X : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ∞ (fun z : Fin n → Fin n → ℂ => Matrix.of.symm (Matrix.of z * X)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«SmoothDeriv».«contDiff_mul_right» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_SmoothDeriv_contDiff_mul_right_4aabd41baf9c
