-- Prove2me | Theorems.hex_6f.hex_4d.Thm_GlobalTheory_T_summable_schwartz_series
-- name    : GlobalTheory.T.summable_schwartz_series
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:00:55.133865+00:00
-- url     : https://prove2.me/theorems/6f4dbf9f-3e6c-5b16-9f0c-b0fc2caec109
-- title:
--   T: summable schwartz series
-- statement:
--   The T construction uses the summable schwartz series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzSeriesStatement.lean#L5-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzSeriesStatement.lean#L5-L9

import Mathlib
import Definitions.hex_5a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzSeries
import Mathlib
import Definitions.hex_f6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.summable_schwartz_series : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type}
    (u : ι → SchwartzMap V ℂ), (∀ k n : ℕ, Summable (fun i => SchwartzMap.seminorm ℂ k n (u i))) →
    ∃ F : SchwartzMap V ℂ, (∀ x, HasSum (fun i => u i x) (F x)) ∧
      ∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, HasSum (fun i => T (u i)) (T F) := by sorry
