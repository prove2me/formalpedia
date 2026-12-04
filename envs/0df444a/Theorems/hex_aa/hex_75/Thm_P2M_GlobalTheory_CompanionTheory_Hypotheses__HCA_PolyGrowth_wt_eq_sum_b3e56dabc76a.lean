-- Prove2me | Theorems.hex_aa.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_eq_sum_b3e56dabc76a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_eq_sum_b3e56dabc76a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:46:29.587845+00:00
-- url     : https://prove2.me/theorems/aa75f7a2-cf9b-54a9-b818-aa422a817111
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt eq sum b3e56dabc76a: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt eq sum b3e56dabc76a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt eq sum b3e56dabc76a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth wt eq sum b3e56dabc76a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L14-L19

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_eq_sum_b3e56dabc76a (g : Matrix (Fin n) (Fin n) ℂ) : wt g = ∑ i, ∑ j, ‖g i j‖ ^ 2 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«wt_eq_sum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_wt_eq_sum_b3e56dabc76a
