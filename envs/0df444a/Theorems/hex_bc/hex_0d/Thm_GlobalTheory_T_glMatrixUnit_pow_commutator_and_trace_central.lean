-- Prove2me | Theorems.hex_bc.hex_0d.Thm_GlobalTheory_T_glMatrixUnit_pow_commutator_and_trace_central
-- name    : GlobalTheory.T.glMatrixUnit_pow_commutator_and_trace_central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:27:26.238512+00:00
-- url     : https://prove2.me/theorems/bc0deb32-683b-5945-b23b-b3e7f27903c8
-- title:
--   T: gl Matrix Unit pow commutator and trace central
-- statement:
--   The T construction uses the gl Matrix Unit pow commutator and trace central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GlMatrixUnitPowCommutatorAndTraceCentralStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GlMatrixUnitPowCommutatorAndTraceCentralStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GlMatrixUnitPowCommutatorAndTraceCentral
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_53.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GlMatrixUnitPowCommutatorAndTraceCentralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.glMatrixUnit_pow_commutator_and_trace_central : ∀ (A : Type) [Ring A] (N : ℕ) (E : Matrix (Fin N) (Fin N) A), GlRel E → ∀ k : ℕ, (∀ a b c d, E a b * (E ^ k) c d - (E ^ k) c d * E a b = (if b = c then (E ^ k) a d else 0) - (if d = a then (E ^ k) c b else 0)) ∧ ∀ a b, E a b * (E ^ k).trace = (E ^ k).trace * E a b := by sorry
