-- Prove2me | Theorems.hex_84.hex_c8.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_op_br
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.op_br
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:00.058308+00:00
-- url     : https://prove2.me/theorems/84c83d04-71f6-5d45-b74f-11ac55839873
-- title:
--   HCD: op br
-- statement:
--   The HCD construction uses the op br property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L244-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L244-L262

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
variable {V : Type} [AddCommGroup V] [Module ℂ V] {lev : Fin n → ℕ}
  {E1 E2 : Fin n → Fin n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.op_br (h : PairRel E1 E2) (y p : Bool × Fin n × Fin n) :
    op E1 E2 y * op E1 E2 p - op E1 E2 p * op E1 E2 y = ev2 E1 E2 (brA y p) - ev2 E1 E2 (brB y p) := by sorry
