-- Prove2me | Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
-- name    : SquareMaximality.Windows.mem_meetingWindowStarts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:17.888489+00:00
-- url     : https://prove2.me/theorems/7a82c287-1aa0-58aa-96b1-dccf0ee6796b
-- title:
--   Windows: mem meeting Window Starts
-- statement:
--   The Windows construction uses the mem meeting Window Starts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L69-L80
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L69-L80

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.mem_meetingWindowStarts {L p t : ℕ} {B : Finset ℕ} :
    t ∈ meetingWindowStarts L p B ↔
      t + p ≤ L ∧ ∃ x ∈ B, t ≤ x ∧ x ≤ t + p := by sorry
