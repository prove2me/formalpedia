-- Prove2me | Theorems.hex_5d.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_trace_exp_smul_de05ce39ee1c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_trace_exp_smul_de05ce39ee1c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:45:41.344143+00:00
-- url     : https://prove2.me/theorems/5d0568fb-41a7-5e80-a085-d21e88d6904c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth trace exp smul de05ce39ee1c: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth trace exp smul de05ce39ee1c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth trace exp smul de05ce39ee1c construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth trace exp smul de05ce39ee1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L110-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L110-L134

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_trace_exp_smul_de05ce39ee1c {L : Matrix (Fin n) (Fin n) ℂ} (hL : L.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (t • L)).trace.re = ∑ i, Real.exp (t * hL.eigenvalues i) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«trace_exp_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_trace_exp_smul_de05ce39ee1c
