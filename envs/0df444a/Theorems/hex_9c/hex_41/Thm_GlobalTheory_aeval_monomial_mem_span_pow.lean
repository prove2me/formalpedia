-- Prove2me | Theorems.hex_9c.hex_41.Thm_GlobalTheory_aeval_monomial_mem_span_pow
-- name    : GlobalTheory.aeval_monomial_mem_span_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:21.874486+00:00
-- url     : https://prove2.me/theorems/9c41c8da-d8a8-57ec-ba6f-7cc566f1c197
-- title:
--   Global Theory: aeval monomial mem span pow
-- statement:
--   The Global Theory construction uses the aeval monomial mem span pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTruncationCongrOfPadicContinuousEvalEqZero.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTruncationCongrOfPadicContinuousEvalEqZero.lean#L16-L22

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_0a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTruncationCongrOfPadicContinuousEvalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.QLog
open GlobalTheory

theorem GlobalTheory.aeval_monomial_mem_span_pow {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {d : ℕ}
    (x : Fin d → A) (N : ℕ) (α : Fin d →₀ ℕ) (hα : N ≤ α.degree) (c : O) :
    MvPolynomial.aeval x (MvPolynomial.monomial α c) ∈ Ideal.span (Set.range x) ^ N := by sorry
