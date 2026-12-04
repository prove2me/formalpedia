-- Prove2me | Theorems.hex_59.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exp_add_smul_real_89fc94a93126
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exp_add_smul_real_89fc94a93126
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:06:03.969034+00:00
-- url     : https://prove2.me/theorems/59721732-a462-5958-81b3-95ba2cb16ce2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA exp add smul real 89fc94a93126: P2 M Global Theory Companion Theory Hypotheses  HCA exp add smul real 89fc94a93126
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA exp add smul real 89fc94a93126 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA exp add smul real 89fc94a93126 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L102-L105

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exp_add_smul_real_89fc94a93126 (X : Matrix (Fin n) (Fin n) ℂ) (s h : ℝ) :
    NormedSpace.exp ((s + h) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (h • X) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«exp_add_smul_real» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_exp_add_smul_real_89fc94a93126
