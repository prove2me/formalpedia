-- Prove2me | Theorems.hex_8c.hex_ce.Thm_GlobalTheory_BinomLeft_natCast_eq_monomial
-- name    : GlobalTheory.BinomLeft.natCast_eq_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:55:38.988398+00:00
-- url     : https://prove2.me/theorems/8cceb92f-b03b-5ae4-b9e8-f38ad124f904
-- title:
--   Binom Left: nat Cast eq monomial
-- statement:
--   The Binom Left construction uses the nat Cast eq monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowFirstAddSecondThreeGroups.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffProdPowFirstAddSecondThreeGroups.lean#L12-L13

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroups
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
open GlobalTheory GlobalTheory.BinomLeft
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.BinomLeft.natCast_eq_monomial {σ : Type} (n : ℕ) : ((n : ℕ) : MvPowerSeries σ R) = monomial 0 (n : R) := by sorry
