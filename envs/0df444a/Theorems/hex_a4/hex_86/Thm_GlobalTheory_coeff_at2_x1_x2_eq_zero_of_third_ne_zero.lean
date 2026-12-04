-- Prove2me | Theorems.hex_a4.hex_86.Thm_GlobalTheory_coeff_at2_x1_x2_eq_zero_of_third_ne_zero
-- name    : GlobalTheory.coeff_at2_x1_x2_eq_zero_of_third_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:33.359395+00:00
-- url     : https://prove2.me/theorems/a4860480-6f9f-5c79-b3b7-c372b695986a
-- title:
--   Global Theory: coeff at2 x1 x2 eq zero of third ne zero
-- statement:
--   The Global Theory construction uses the coeff at2 x1 x2 eq zero of third ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZero.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZero.lean#L10-L28

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_c8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory

theorem GlobalTheory.coeff_at2_x1_x2_eq_zero_of_third_ne_zero {R : Type} [CommRing R] {d : ℕ}
    (c : MvPowerSeries (Fin d ⊕ Fin d) R) (a b e : Fin d →₀ ℕ) (he : e ≠ 0) :
    coeff (Finsupp.sumElim a (Finsupp.sumElim b e)) (at2 c x1 x2) = 0 := by sorry
