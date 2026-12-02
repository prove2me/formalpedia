-- Prove2me | Theorems.hex_cc.hex_cd.Thm_SquareMaximality_Windows_one_dimensional_window
-- name    : SquareMaximality.Windows.one_dimensional_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:35.686171+00:00
-- url     : https://prove2.me/theorems/cccdd520-99e6-5a0f-b5e3-4109e5902af1
-- title:
--   Windows: one dimensional window
-- statement:
--   **One-dimensional window lemma (Lemma 4.1).**
--
--   If `B ⊆ {0, ..., L}` and `0 ≤ p ≤ L`, then the number of length-`p`
--   integer windows in the line which meet `B` is at most `|B| + p i(B)`,
--   where `i(B)` is the number of internal interval components.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L277-L309
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L277-L309

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.one_dimensional_window (L p : ℕ) (B : Finset ℕ)
    (_hB : B ⊆ line L) (_hp : p ≤ L) :
    (meetingWindowStarts L p B).card ≤
      B.card + p * (internalRunStarts L B).card := by sorry
