-- Prove2me | Theorems.hex_7c.hex_32.Thm_SquareMaximality_Windows_intervalComponent_injective_on_internal_starts
-- name    : SquareMaximality.Windows.intervalComponent_injective_on_internal_starts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:34.763736+00:00
-- url     : https://prove2.me/theorems/7c323302-8a9e-5fda-9713-4b7172b49d68
-- title:
--   Windows: interval Component injective on internal starts
-- statement:
--   The Windows construction uses the interval Component injective on internal starts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L135-L147
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L135-L147

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.intervalComponent_injective_on_internal_starts (L : ℕ) (B : Finset ℕ) :
    Set.InjOn (intervalComponent L B) (internalRunStarts L B) := by sorry
