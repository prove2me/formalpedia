-- Prove2me | Theorems.hex_d6.hex_1b.Thm_GlobalTheory_T_class_vanishes_away_nonZeroDivisor
-- name    : GlobalTheory.T.class_vanishes_away_nonZeroDivisor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:11:57.428391+00:00
-- url     : https://prove2.me/theorems/d61b9642-cf0f-5775-afd3-0a793bfb633f
-- title:
--   T: class vanishes away non Zero Divisor
-- statement:
--   The T construction uses the class vanishes away non Zero Divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonZeroDivisorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonZeroDivisorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonZeroDivisor
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_40.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonZeroDivisorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.class_vanishes_away_nonZeroDivisor : ∀ (q : ℕ) (R : Type) [CommRing R], IsUnit (q : R) → ∀ (n i : ℤ) (z : Ht q (sp R) n i), pull _ (spMap (algebraMap R (FractionRing R))) _ _ z = 0 → ∃ g ∈ nonZeroDivisors R, pull _ (spMap (algebraMap R (Localization.Away g))) _ _ z = 0 := by sorry
