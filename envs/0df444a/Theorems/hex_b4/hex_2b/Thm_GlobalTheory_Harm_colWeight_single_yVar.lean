-- Prove2me | Theorems.hex_b4.hex_2b.Thm_GlobalTheory_Harm_colWeight_single_yVar
-- name    : GlobalTheory.Harm.colWeight_single_yVar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:59.109109+00:00
-- url     : https://prove2.me/theorems/b42b9082-3f0a-4f48-91f6-1f43d6be02e1
-- title:
--   Harm: col Weight single y Var
-- statement:
--   The Harm construction uses the col Weight single y Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L151-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L151-L159

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}

theorem GlobalTheory.Harm.colWeight_single_yVar [DecidableEq T] [DecidableEq κ] (t t' : T) (b : Fin q) (k j : κ) :
    colWeight (Finsupp.single (yVar t' b j : Var T p q κ) 1) t k =
      if t' = t ∧ j = k then -1 else 0 := by sorry
