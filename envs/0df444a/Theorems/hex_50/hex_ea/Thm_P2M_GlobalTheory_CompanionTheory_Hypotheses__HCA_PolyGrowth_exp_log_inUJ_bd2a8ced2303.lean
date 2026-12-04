-- Prove2me | Theorems.hex_50.hex_ea.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_log_inUJ_bd2a8ced2303
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_log_inUJ_bd2a8ced2303
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:05:09.064706+00:00
-- url     : https://prove2.me/theorems/50ea7a74-e95a-55a5-9b58-d04d293916ae
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp log in UJ bd2a8ced2303: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp log in UJ bd2a8ced2303
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp log in UJ bd2a8ced2303 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exp log in UJ bd2a8ced2303 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L202-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L202-L212

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_log_inUJ_bd2a8ced2303 {g L : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) (hL : Lᴴ = L)
    (he : NormedSpace.exp L = gᴴ * g) (s : ℝ) : inUJ ε (NormedSpace.exp (s • L)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«exp_log_inUJ» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exp_log_inUJ_bd2a8ced2303
