-- Prove2me | Theorems.hex_c9.hex_d0.Thm_GlobalTheory_T_powerSeries_as_rat_hahnSeries_fractional_q
-- name    : GlobalTheory.T.powerSeries_as_rat_hahnSeries_fractional_q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:51:31.516954+00:00
-- url     : https://prove2.me/theorems/c9d0caa1-e8a8-45e3-99ed-20383066e4c2
-- title:
--   T: power Series as rat hahn Series fractional q
-- statement:
--   The T construction uses the power Series as rat hahn Series fractional q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesAsRatHahnSeriesFractionalQStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesAsRatHahnSeriesFractionalQStatement.lean#L12-L13

import Mathlib
import Definitions.hex_d0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesAsRatHahnSeriesFractionalQ
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesAsRatHahnSeriesFractionalQStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.powerSeries_as_rat_hahnSeries_fractional_q : ∀ (Ω : Type) [Field Ω] (N : ℕ), 0 < N → ∃ Φ : PowerSeries Ω →+* HahnSeries ℚ Ω, (∀ (p : PowerSeries Ω) (k : ℕ), (Φ p).coeff ((k : ℚ) / N) = PowerSeries.coeff k p) ∧ ∀ (p : PowerSeries Ω) (r : ℚ), (∀ k : ℕ, r ≠ (k : ℚ) / N) → (Φ p).coeff r = 0 := by sorry
