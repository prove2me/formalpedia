-- Prove2me | Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
-- name    : SquareMaximality.Windows.mem_intervalComponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:19.971168+00:00
-- url     : https://prove2.me/theorems/5fc08bb8-5f11-5cda-838a-0a5017a02768
-- title:
--   Windows: mem interval Component
-- statement:
--   The Windows construction uses the mem interval Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L91-L95
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L91-L95

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.mem_intervalComponent {L a x : ℕ} {B : Finset ℕ} :
    x ∈ intervalComponent L B a ↔
      a ≤ x ∧ x ≤ L ∧ Finset.Icc a x ⊆ B := by sorry
