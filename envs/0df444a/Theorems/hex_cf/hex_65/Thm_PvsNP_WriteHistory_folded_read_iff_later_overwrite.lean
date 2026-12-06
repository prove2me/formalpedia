-- Prove2me | Theorems.hex_cf.hex_65.Thm_PvsNP_WriteHistory_folded_read_iff_later_overwrite
-- name    : PvsNP.WriteHistory.folded_read_iff_later_overwrite
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T04:54:46.525218+00:00
-- url     : https://prove2.me/theorems/cf65ff44-7b45-5b5b-8d82-976eb7c8064d
-- title:
--   An exact cell-history read can be checked without a last-write pointer
-- statement:
--   Fix a cell, an initial symbol, and a finite sequence of slots, each of which either leaves the cell unchanged or writes a symbol. The final symbol equals a claimed symbol if and only if both of the following hold. If the initial symbol is different from the claim, some slot writes to the cell. For every slot that writes a symbol different from the claim, some strictly later slot writes to the cell. The later write need only exist within the prefix under consideration. The criterion does not require an explicit latest-write index.
-- source:
--   Last-write elimination for fixed-alternation verification of a succinctly represented computation history.

import Mathlib

set_option autoImplicit false

theorem PvsNP.WriteHistory.folded_read_iff_later_overwrite {Symbol : Type*} (initial value : Symbol)
    (event : ℕ → Option Symbol) (t : ℕ) :
    (List.range t).foldl (fun current u => (event u).getD current) initial = value ↔
      (initial ≠ value → ∃ u < t, (event u).isSome = true) ∧
      ∀ u < t, ∀ a : Symbol, event u = some a → a ≠ value →
        ∃ v, u < v ∧ v < t ∧ (event v).isSome = true := by sorry
