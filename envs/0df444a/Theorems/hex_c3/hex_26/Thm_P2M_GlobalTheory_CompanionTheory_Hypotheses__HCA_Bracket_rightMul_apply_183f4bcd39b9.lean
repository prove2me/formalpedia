-- Prove2me | Theorems.hex_c3.hex_26.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_rightMul_apply_183f4bcd39b9
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_rightMul_apply_183f4bcd39b9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:57.701558+00:00
-- url     : https://prove2.me/theorems/c3263e0c-b118-5aa1-b386-97525e378076
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket right Mul apply 183f4bcd39b9: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket right Mul apply 183f4bcd39b9
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket right Mul apply 183f4bcd39b9 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket right Mul apply 183f4bcd39b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L24-L25

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Bracket
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_rightMul_apply_183f4bcd39b9 (Y : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → Fin n → ℂ) :
    rightMul Y z = Matrix.of.symm (Matrix.of z * Y) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«rightMul_apply» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_rightMul_apply_183f4bcd39b9
