-- Prove2me | Theorems.hex_65.hex_c7.Thm_GlobalTheory_T_add_mul_le_of_pow_le_of_large
-- name    : GlobalTheory.T.add_mul_le_of_pow_le_of_large
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:27.35737+00:00
-- url     : https://prove2.me/theorems/65c71bf7-6997-5405-bde1-d43482c67377
-- title:
--   T: add mul le of pow le of large
-- statement:
--   The T construction uses the add mul le of pow le of large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddMulLeOfPowLeOfLargeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddMulLeOfPowLeOfLargeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_06.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddMulLeOfPowLeOfLarge
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddMulLeOfPowLeOfLargeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.add_mul_le_of_pow_le_of_large : ∀ (p L m : ℕ), 2 ≤ p → ∃ M0 : ℕ, ∀ n v : ℕ, M0 ≤ n → p ^ v ≤ n → (v + m) * L ≤ n := by sorry
