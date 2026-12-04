-- Prove2me | Theorems.hex_50.hex_3f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_wt_eq_hs_003a3f335f47
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_wt_eq_hs_003a3f335f47
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:06.028258+00:00
-- url     : https://prove2.me/theorems/503f2f81-641f-5e4f-96fd-2a6b974673a4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Volume wt eq hs 003a3f335f47: P2 M Global Theory Companion Theory Hypotheses  HCA Volume wt eq hs 003a3f335f47
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Volume wt eq hs 003a3f335f47 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Volume wt eq hs 003a3f335f47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RpowNegLeOfDichotomy.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RpowNegLeOfDichotomy.lean#L13-L21

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_04.hex_70.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_OneAddHsInvPowLintegralLtTop
import Definitions.hex_0e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RpowNegLeOfDichotomy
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Volume
open MeasureTheory

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_wt_eq_hs_003a3f335f47 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : wt M = Formalism.REAL.hs M := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Volume».«wt_eq_hs» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_wt_eq_hs_003a3f335f47
