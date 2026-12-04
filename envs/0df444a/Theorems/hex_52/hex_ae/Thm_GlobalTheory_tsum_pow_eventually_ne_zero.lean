-- Prove2me | Theorems.hex_52.hex_ae.Thm_GlobalTheory_tsum_pow_eventually_ne_zero
-- name    : GlobalTheory.tsum_pow_eventually_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:33:41.363479+00:00
-- url     : https://prove2.me/theorems/52ae95ac-9a07-56a0-949b-72318a7e89d8
-- title:
--   Global Theory: tsum pow eventually ne zero
-- statement:
--   The Global Theory construction uses the tsum pow eventually ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeTsumPowNeZeroOfSingleUnit.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeTsumPowNeZeroOfSingleUnit.lean#L7-L24

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_29.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeTsumPowNeZeroOfSingleUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory

theorem GlobalTheory.tsum_pow_eventually_ne_zero : ∀ {ι : Type} (a : ι → ℂ) (i0 : ι) (k0 : ℕ), a i0 = 1 → (∀ i, ‖a i‖ ≤ 1) → (∀ i, i ≠ i0 → ‖a i‖ < 1) → Summable (fun i => ‖a i‖ ^ k0) → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∑' i, a i ^ k ≠ 0 := by sorry
