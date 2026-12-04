-- Prove2me | Theorems.hex_58.hex_cd.Thm_GlobalTheory_ConvSeries_summable_of_summable_seminorm
-- name    : GlobalTheory.ConvSeries.summable_of_summable_seminorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:47:31.598129+00:00
-- url     : https://prove2.me/theorems/58cd9b16-0c35-54c5-b6d2-1b4ed5e89dc4
-- title:
--   Conv Series: summable of summable seminorm
-- statement:
--   The Conv Series construction uses the summable of summable seminorm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzOfSummableSeminorms.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzOfSummableSeminorms.lean#L18-L33

import Mathlib
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowForm
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_f9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzOfSummableSeminorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ConvSeries

theorem GlobalTheory.ConvSeries.summable_of_summable_seminorm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℕ → SchwartzMap E ℂ)
    (h : ∀ k n, Summable (fun j => SchwartzMap.seminorm ℂ k n (t j))) : Summable t := by sorry
