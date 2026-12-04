-- Prove2me | Theorems.hex_53.hex_44.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_right_inv_of_inUJ_82b44842603f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_right_inv_of_inUJ_82b44842603f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:05:53.75527+00:00
-- url     : https://prove2.me/theorems/5344a3b9-1af5-5514-855c-651c78a1a649
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth right inv of in UJ 82b44842603f: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth right inv of in UJ 82b44842603f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth right inv of in UJ 82b44842603f construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth right inv of in UJ 82b44842603f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L188-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L188-L189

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_right_inv_of_inUJ_82b44842603f {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) : g * (Jm ε * gᴴ * Jm ε) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«right_inv_of_inUJ» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_right_inv_of_inUJ_82b44842603f
