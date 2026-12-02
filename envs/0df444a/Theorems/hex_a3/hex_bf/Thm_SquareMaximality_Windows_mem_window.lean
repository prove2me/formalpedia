-- Prove2me | Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
-- name    : SquareMaximality.Windows.mem_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:15.728333+00:00
-- url     : https://prove2.me/theorems/a3bf6fe9-e1bb-51d4-ae7c-ea095184ed3d
-- title:
--   Windows: mem window
-- statement:
--   The Windows construction uses the mem window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L61-L62
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L61-L62

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.mem_window {t p x : ℕ} : x ∈ window t p ↔ t ≤ x ∧ x ≤ t + p := by sorry
