-- Prove2me | Theorems.hex_a4.hex_0f.Thm_GlobalTheory_one_div_succ_rpow_one_add_le_telescope
-- name    : GlobalTheory.one_div_succ_rpow_one_add_le_telescope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:02.793736+00:00
-- url     : https://prove2.me/theorems/a40f1107-732f-52ea-bad7-d8853a81e082
-- title:
--   Global Theory: one div succ rpow one add le telescope
-- statement:
--   The Global Theory construction uses the one div succ rpow one add le telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowInvOneSubOneDivRpowLe.lean#L6-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowInvOneSubOneDivRpowLe.lean#L6-L29

import Mathlib
import Definitions.hex_fc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.one_div_succ_rpow_one_add_le_telescope {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    1 / (x + 1) ^ (1 + s) ≤ (1 / x ^ s - 1 / (x + 1) ^ s) / s := by sorry
