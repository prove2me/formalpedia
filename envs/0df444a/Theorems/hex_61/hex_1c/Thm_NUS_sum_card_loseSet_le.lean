-- Prove2me | Theorems.hex_61.hex_1c.Thm_NUS_sum_card_loseSet_le
-- name    : NUS.sum_card_loseSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:00:39.897637+00:00
-- url     : https://prove2.me/theorems/611cf391-0fe1-4ab3-bd68-b7ca6f33f491
-- title:
--   NUS: sum card lose Set le
-- statement:
--   A covered vertex loses coverage for at most one switched-off coordinate:
--   the lose-sets are pairwise disjoint and contained in the covered set.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L811-L823
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L811-L823

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.sum_card_loseSet_le (R : Finset (Configuration V)) (σ ω : V → Bool) :
    ∑ u : V, (loseSet R σ ω u).card ≤ (coveredSet R σ ω).card := by sorry
