-- Prove2me | Theorems.hex_d3.hex_82.Thm_GlobalTheory_Harm_colWeight_single_xVar
-- name    : GlobalTheory.Harm.colWeight_single_xVar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:51:45.972007+00:00
-- url     : https://prove2.me/theorems/d382289b-8aea-4a11-a1d1-9025fffb069e
-- title:
--   Harm: col Weight single x Var
-- statement:
--   The Harm construction uses the col Weight single x Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L141-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L141-L149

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

theorem GlobalTheory.Harm.colWeight_single_xVar [DecidableEq T] [DecidableEq κ] (t t' : T) (a : Fin p) (k j : κ) :
    colWeight (Finsupp.single (xVar t' a j : Var T p q κ) 1) t k =
      if t' = t ∧ j = k then 1 else 0 := by sorry
