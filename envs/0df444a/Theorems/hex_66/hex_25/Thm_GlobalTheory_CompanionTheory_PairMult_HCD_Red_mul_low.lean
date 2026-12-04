-- Prove2me | Theorems.hex_66.hex_25.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_Red_mul_low
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.Red.mul_low
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:14:55.566219+00:00
-- url     : https://prove2.me/theorems/6625ebb4-628a-5369-8f6f-17f77c94e0ba
-- title:
--   Red: mul low
-- statement:
--   The Red construction uses the mul low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L351-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L351-L356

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
variable {lev : Fin n → ℕ}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.Red.mul_low {a : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (h : Red lev a)
    (p : Bool × Fin n × Fin n) (hp : lev p.2.2 ≤ lev p.2.1) : Red lev (a * FreeAlgebra.ι ℂ p) := by sorry
