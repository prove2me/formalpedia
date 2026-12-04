-- Prove2me | Theorems.hex_ba.hex_a8.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_congruenceCondition_mul
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.congruenceCondition_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:05:28.128615+00:00
-- url     : https://prove2.me/theorems/baa8ce49-e5f1-50cb-95c7-cd00f2fb2152
-- title:
--   HCD: congruence Condition mul
-- statement:
--   The HCD construction uses the congruence Condition mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L42-L52

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.PairMult.HCD.congruenceCondition_mul {Z T S : Module.End ℂ V} (hT : T ∈ PP Z) {m : ℕ} (hS : adZ Z S = (m : ℂ) • S) :
    T * S ∈ PP Z := by sorry
