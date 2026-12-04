-- Prove2me | Theorems.hex_d4.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_sign_conj_log_394afb9ec595
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_sign_conj_log_394afb9ec595
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:03:04.050338+00:00
-- url     : https://prove2.me/theorems/d4c252a1-375e-552b-a6af-0d0936a787f9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth sign conj log 394afb9ec595: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth sign conj log 394afb9ec595
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth sign conj log 394afb9ec595 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth sign conj log 394afb9ec595 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L191-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L191-L200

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_sign_conj_log_394afb9ec595 {g L : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) (hL : Lᴴ = L)
    (he : NormedSpace.exp L = gᴴ * g) : Jm ε * L * Jm ε = -L := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«sign_conj_log» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_sign_conj_log_394afb9ec595
