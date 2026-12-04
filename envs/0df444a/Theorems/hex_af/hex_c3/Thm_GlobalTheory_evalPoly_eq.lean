-- Prove2me | Theorems.hex_af.hex_c3.Thm_GlobalTheory_evalPoly_eq
-- name    : GlobalTheory.evalPoly_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:45.209643+00:00
-- url     : https://prove2.me/theorems/afc38e5c-69f5-5b2c-b885-ed4168dec830
-- title:
--   Global Theory: eval Poly eq
-- statement:
--   The Global Theory construction uses the eval Poly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTruncationCongrOfPadicContinuousEvalEqZero.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTruncationCongrOfPadicContinuousEvalEqZero.lean#L8-L14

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

theorem GlobalTheory.evalPoly_eq {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {d : ℕ}
    (x : Fin d → A) (E : MvPowerSeries (Fin d) O →ₐ[O] A) (hX : ∀ i, E (MvPowerSeries.X i) = x i)
    (P : MvPolynomial (Fin d) O) : E (P : MvPowerSeries (Fin d) O) = MvPolynomial.aeval x P := by sorry
