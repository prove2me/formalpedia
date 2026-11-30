-- Prove2me | Theorems.hex_76.hex_8d.Thm_GlobalTheory_Harm_colLie_monomial
-- name    : GlobalTheory.Harm.colLie_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:45:47.126003+00:00
-- url     : https://prove2.me/theorems/768dd1b0-7cc5-464c-8b1d-8a61dc236db8
-- title:
--   Harm: col Lie monomial
-- statement:
--   The Harm construction uses the col Lie monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L161-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L161-L164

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

theorem GlobalTheory.Harm.colLie_monomial (t : T) (k : κ) (m : Var T p q κ →₀ ℕ) (c : R) :
    colLie R p q t k k (monomial m c) = (colWeight m t k : R) • monomial m c := by sorry
