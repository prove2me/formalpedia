-- Prove2me | Theorems.hex_94.hex_66.Thm_GlobalTheory_Katz_coeff_at2_x2_x3_eq_zero_of_first_ne_zero
-- name    : GlobalTheory.Katz.coeff_at2_x2_x3_eq_zero_of_first_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:22:40.228682+00:00
-- url     : https://prove2.me/theorems/9466adf1-7f67-5659-bbdb-c0f53bfa419d
-- title:
--   Katz: coeff at2 x2 x3 eq zero of first ne zero
-- statement:
--   The Katz construction uses the coeff at2 x2 x3 eq zero of first ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZero.lean#L10-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZero.lean#L10-L43

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_37.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
set_option autoImplicit false
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.coeff_at2_x2_x3_eq_zero_of_first_ne_zero {R : Type} [CommRing R] {d : ℕ} (c : MvPowerSeries (Fin d ⊕ Fin d) R)
    (a b e : Fin d →₀ ℕ) (ha : a ≠ 0) :
    coeff (Finsupp.sumElim a (Finsupp.sumElim b e)) (at2 c x2 x3) = 0 := by sorry
