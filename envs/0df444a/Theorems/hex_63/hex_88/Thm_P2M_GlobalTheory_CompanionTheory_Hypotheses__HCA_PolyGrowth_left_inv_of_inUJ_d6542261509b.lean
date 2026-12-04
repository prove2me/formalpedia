-- Prove2me | Theorems.hex_63.hex_88.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_left_inv_of_inUJ_d6542261509b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_left_inv_of_inUJ_d6542261509b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:45:43.166312+00:00
-- url     : https://prove2.me/theorems/63888c96-89c1-5b25-8506-175b21de2a49
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth left inv of in UJ d6542261509b: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth left inv of in UJ d6542261509b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth left inv of in UJ d6542261509b construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth left inv of in UJ d6542261509b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L184-L186

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
import Theorems.hex_61.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_S7_left_inv_of_inUJ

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_left_inv_of_inUJ_d6542261509b {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) : Jm ε * gᴴ * Jm ε * g = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«left_inv_of_inUJ» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_left_inv_of_inUJ_d6542261509b
