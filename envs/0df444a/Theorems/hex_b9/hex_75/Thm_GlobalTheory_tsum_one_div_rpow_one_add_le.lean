-- Prove2me | Theorems.hex_b9.hex_75.Thm_GlobalTheory_tsum_one_div_rpow_one_add_le
-- name    : GlobalTheory.tsum_one_div_rpow_one_add_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:42:18.402924+00:00
-- url     : https://prove2.me/theorems/b9757916-82e2-56e6-a025-1465ec7e6da3
-- title:
--   Global Theory: tsum one div rpow one add le
-- statement:
--   The Global Theory construction uses the tsum one div rpow one add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowInvOneSubOneDivRpowLe.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowInvOneSubOneDivRpowLe.lean#L48-L59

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

theorem GlobalTheory.tsum_one_div_rpow_one_add_le {s : ℝ} (hs : 0 < s) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + s) ≤ 1 + 1 / s := by sorry
