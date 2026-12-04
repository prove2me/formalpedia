-- Prove2me | Theorems.hex_bb.hex_24.Thm_P2M_GlobalTheory_CompanionTheory_PairMult_HCD_evB___of_eq_93590d12e4c3
-- name    : P2M_GlobalTheory_CompanionTheory_PairMult_HCD_evB___of_eq_93590d12e4c3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:16:16.001881+00:00
-- url     : https://prove2.me/theorems/bb24258b-8140-5fd8-a71e-6e087b8b72de
-- title:
--   P2 M Global Theory Companion Theory Pair Mult HCD ev B   of eq 93590d12e4c3: P2 M Global Theory Companion Theory Pair Mult HCD ev B   of eq 93590d12e4c3
-- statement:
--   The P2 M Global Theory Companion Theory Pair Mult HCD ev B   of eq 93590d12e4c3 construction uses the P2 M Global Theory Companion Theory Pair Mult HCD ev B   of eq 93590d12e4c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L92-L95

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

theorem P2M_GlobalTheory_CompanionTheory_PairMult_HCD_evB___of_eq_93590d12e4c3 (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    {x : Bool × Fin n × Fin n} (h : lev x.2.1 = lev x.2.2) :
    evB lev E1 E2 (FreeAlgebra.ι ℂ x) = op E1 E2 x := by sorry

alias «GlobalTheory».«CompanionTheory».«PairMult».«HCD».«evB_ι_of_eq» := P2M_GlobalTheory_CompanionTheory_PairMult_HCD_evB___of_eq_93590d12e4c3
