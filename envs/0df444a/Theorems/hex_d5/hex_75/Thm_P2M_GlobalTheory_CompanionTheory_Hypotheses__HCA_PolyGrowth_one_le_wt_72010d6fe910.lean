-- Prove2me | Theorems.hex_d5.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_one_le_wt_72010d6fe910
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_one_le_wt_72010d6fe910
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:05:24.552772+00:00
-- url     : https://prove2.me/theorems/d5753e58-9a1e-536f-bc8b-bd6341c307a7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth one le wt 72010d6fe910: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth one le wt 72010d6fe910
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth one le wt 72010d6fe910 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth one le wt 72010d6fe910 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L28-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L28-L44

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_one_le_wt_72010d6fe910 {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) (a : Fin n) : 1 ≤ wt g := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«one_le_wt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_one_le_wt_72010d6fe910
