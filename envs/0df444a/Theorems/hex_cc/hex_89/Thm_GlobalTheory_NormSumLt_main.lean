-- Prove2me | Theorems.hex_cc.hex_89.Thm_GlobalTheory_NormSumLt_main
-- name    : GlobalTheory.NormSumLt.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:00:50.255931+00:00
-- url     : https://prove2.me/theorems/cc894fc8-5375-422a-ae7b-f47467447292
-- title:
--   Norm Sum Lt: main
-- statement:
--   The Norm Sum Lt construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormSumLt.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormSumLt.lean#L17-L20

import Mathlib
import Definitions.hex_b7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSumLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSumLt
universe u_1

theorem GlobalTheory.NormSumLt.main : ∀ {K : Type u_1} [inst : NormedField K] [IsUltrametricDist K] (s : Finset ℕ) (f : ℕ → K) {r : ℝ}, (0 : ℝ) < r → (∀ i ∈ s, ‖f i‖ < r) → ‖∑ i ∈ s, f i‖ < r := by sorry
