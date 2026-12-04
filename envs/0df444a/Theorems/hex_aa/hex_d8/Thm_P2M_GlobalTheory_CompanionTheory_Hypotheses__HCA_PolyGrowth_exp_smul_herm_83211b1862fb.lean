-- Prove2me | Theorems.hex_aa.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_smul_herm_83211b1862fb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_smul_herm_83211b1862fb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:46:00.213519+00:00
-- url     : https://prove2.me/theorems/aad8eb8d-b06c-5839-b306-22693c1e9a4d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp smul herm 83211b1862fb: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp smul herm 83211b1862fb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp smul herm 83211b1862fb construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp smul herm 83211b1862fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L140-L142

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_smul_herm_83211b1862fb {L : Matrix (Fin n) (Fin n) ℂ} (hL : Lᴴ = L) (s : ℝ) :
    (NormedSpace.exp (s • L))ᴴ = NormedSpace.exp (s • L) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«exp_smul_herm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_smul_herm_83211b1862fb
