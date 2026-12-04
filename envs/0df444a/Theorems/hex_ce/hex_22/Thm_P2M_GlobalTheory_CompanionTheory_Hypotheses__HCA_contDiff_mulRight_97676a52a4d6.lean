-- Prove2me | Theorems.hex_ce.hex_22.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_contDiff_mulRight_97676a52a4d6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_contDiff_mulRight_97676a52a4d6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:45.796978+00:00
-- url     : https://prove2.me/theorems/ce2299b9-1468-55d1-8a26-882d2ca405fb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA cont Diff mul Right 97676a52a4d6: P2 M Global Theory Companion Theory Hypotheses  HCA cont Diff mul Right 97676a52a4d6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA cont Diff mul Right 97676a52a4d6 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA cont Diff mul Right 97676a52a4d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorsInvariantSubspace.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SmoothVectorsInvariantSubspace.lean#L11-L20

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_dc.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspace
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_contDiff_mulRight_97676a52a4d6 {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ∞ (fun z : Fin n → Fin n → ℂ => (fun i j => (Matrix.of z * g) i j : Fin n → Fin n → ℂ)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«contDiff_mulRight» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_contDiff_mulRight_97676a52a4d6
