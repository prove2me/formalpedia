-- Prove2me | Theorems.hex_7b.hex_e3.Thm_GlobalTheory_Diag_PG_duWin_three_of_count
-- name    : GlobalTheory.Diag.PG.duWin_three_of_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:36:14.809498+00:00
-- url     : https://prove2.me/theorems/7be383ab-fa53-5a47-abc0-cbe573ed7545
-- title:
--   PG: du Win three of count
-- statement:
--   The PG construction uses the du Win three of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DuWinThreeOfCount.lean#L60-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DuWinThreeOfCount.lean#L60-L93

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_4f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DuWinThreeOfCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Diag.PG
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open GlobalTheory.Diag.PG.DuWinThree

theorem GlobalTheory.Diag.PG.duWin_three_of_count : ∀ D : D7, (∀ u, (D.duS u : ℝ) = ((D.mem u).A.duStar : ℝ) *
    (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f) → DuWin D 3 := by sorry
