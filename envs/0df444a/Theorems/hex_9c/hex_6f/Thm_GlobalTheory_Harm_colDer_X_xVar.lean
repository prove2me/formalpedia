-- Prove2me | Theorems.hex_9c.hex_6f.Thm_GlobalTheory_Harm_colDer_X_xVar
-- name    : GlobalTheory.Harm.colDer_X_xVar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:45:18.024296+00:00
-- url     : https://prove2.me/theorems/9c6f4acd-371d-4cfe-aeb9-9b90c2f5160a
-- title:
--   Harm: col Der X x Var
-- statement:
--   The Harm construction uses the col Der X x Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L114-L122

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

theorem GlobalTheory.Harm.colDer_X_xVar [DecidableEq T] [DecidableEq κ] (t t' : T) (k l j : κ) (a : Fin p) :
    colDer R p q t k l (X (xVar t' a j)) = if t' = t ∧ j = l then X (xVar t a k) else 0 := by sorry
