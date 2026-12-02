-- Prove2me | Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
-- name    : SquareMaximality.Windows.mem_internalRunStarts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:17.551031+00:00
-- url     : https://prove2.me/theorems/66933bf5-12b3-5c48-8b87-0726c8efb6f7
-- title:
--   Windows: mem internal Run Starts
-- statement:
--   The Windows construction uses the mem internal Run Starts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L86-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L86-L89

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.mem_internalRunStarts {L a : ℕ} {B : Finset ℕ} :
    a ∈ internalRunStarts L B ↔
      a ≤ L ∧ 0 < a ∧ a ∈ B ∧ a - 1 ∉ B ∧ a ∉ rightBoundaryRun L B := by sorry
