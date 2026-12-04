-- Prove2me | Theorems.hex_7e.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_mnorm_nonneg__16ca9e0bba94
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_mnorm_nonneg__16ca9e0bba94
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:38.025682+00:00
-- url     : https://prove2.me/theorems/7e1fb203-3136-5ebe-89b1-739171eff4fb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA mnorm nonneg  16ca9e0bba94: P2 M Global Theory Companion Theory Hypotheses  HCA mnorm nonneg  16ca9e0bba94
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA mnorm nonneg  16ca9e0bba94 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA mnorm nonneg  16ca9e0bba94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L162-L164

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_mnorm_nonneg__16ca9e0bba94 (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ mnorm X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«mnorm_nonneg'» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_mnorm_nonneg__16ca9e0bba94
