-- Prove2me | Theorems.hex_5a.hex_76.Thm_GlobalTheory_Harm_colLie_apply
-- name    : GlobalTheory.Harm.colLie_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:44:53.638367+00:00
-- url     : https://prove2.me/theorems/5a7616f1-a1c8-4570-8fc4-ce98f45b5f7f
-- title:
--   Harm: col Lie apply
-- statement:
--   The Harm construction uses the col Lie apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L110-L112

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

theorem GlobalTheory.Harm.colLie_apply (t : T) (k l : κ) (P : Poly R T p q κ) :
    colLie R p q t k l P = ∑ a, X (xVar t a k) * pderiv (xVar t a l) P -
      ∑ b, X (yVar t b l) * pderiv (yVar t b k) P := by sorry
