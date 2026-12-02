-- Prove2me | Theorems.hex_53.hex_fd.Thm_SquareMaximality_Windows_intervalComponent_subset_B
-- name    : SquareMaximality.Windows.intervalComponent_subset_B
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:35.886595+00:00
-- url     : https://prove2.me/theorems/53fd44ee-9d0b-57b6-9817-abda60a93572
-- title:
--   Windows: interval Component subset B
-- statement:
--   The Windows construction uses the interval Component subset B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L109-L113
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L109-L113

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.intervalComponent_subset_B {L a : ℕ} {B : Finset ℕ} :
    intervalComponent L B a ⊆ B := by sorry
