-- Prove2me | Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
-- name    : SquareMaximality.Windows.mem_validWindowStarts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:15.52765+00:00
-- url     : https://prove2.me/theorems/80b68ade-0570-573c-adf5-949022d87910
-- title:
--   Windows: mem valid Window Starts
-- statement:
--   The Windows construction uses the mem valid Window Starts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L64-L67
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L64-L67

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.mem_validWindowStarts {L p t : ℕ} :
    t ∈ validWindowStarts L p ↔ t + p ≤ L := by sorry
