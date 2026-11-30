-- Prove2me | Theorems.hex_a5.hex_39.Thm_GlobalTheory_RadicalDimSum_dimN_eq_sum_pairs
-- name    : GlobalTheory.RadicalDimSum.dimN_eq_sum_pairs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:26:45.939386+00:00
-- url     : https://prove2.me/theorems/a539c15c-889f-56e8-9548-3cbe2bd04e1e
-- title:
--   Radical Dim Sum: dim N eq sum pairs
-- statement:
--   The Radical Dim Sum construction uses the dim N eq sum pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnipotentDimEqSumPairs.lean#L54-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnipotentDimEqSumPairs.lean#L54-L83

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_8d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubledFlagSumEqUnipotentDimAndLayerProd
import Definitions.hex_fd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentDimEqSumPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadicalDimSum

theorem GlobalTheory.RadicalDimSum.dimN_eq_sum_pairs : ∀ (n a : ℕ) (j : Fin a → ℕ) (r : ℕ → ℕ), (∀ i : Fin a, r i = j i ∧ r (2 * a - i) = j i) → r a = n - 2 * ∑ i, j i → (∀ b, 2 * a + 1 ≤ b → r b = 0) → dimN n j = ∑ c ∈ Finset.range (2 * a + 1), ∑ b ∈ Finset.range (2 * a + 1), r b * r (b + c + 1) := by sorry
