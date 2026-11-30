-- Prove2me | Theorems.hex_b3.hex_c3.Thm_P2M_GlobalTheory_multiset_mem_list_sum__bbff30fb5356
-- name    : P2M_GlobalTheory_multiset_mem_list_sum__bbff30fb5356
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:15.026052+00:00
-- url     : https://prove2.me/theorems/b3c32d22-d1d0-4d97-ab98-0abf82965e1b
-- title:
--   P2 M Global Theory multiset mem list sum  bbff30fb5356: P2 M Global Theory multiset mem list sum  bbff30fb5356
-- statement:
--   The P2 M Global Theory multiset mem list sum  bbff30fb5356 construction uses the P2 M Global Theory multiset mem list sum  bbff30fb5356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SegmentEigenvalueSumFormula.lean#L5-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SegmentEigenvalueSumFormula.lean#L5-L9

import Mathlib
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem P2M_GlobalTheory_multiset_mem_list_sum__bbff30fb5356 {α : Type*} (l : List (Multiset α)) (x : α) :
    x ∈ l.sum ↔ ∃ m ∈ l, x ∈ m := by sorry

alias «GlobalTheory».«multiset_mem_list_sum'» := P2M_GlobalTheory_multiset_mem_list_sum__bbff30fb5356
