-- Prove2me | Theorems.hex_a7.hex_06.Thm_DynStrings_Supplement_fusion_merge_copy_advances_cursor
-- name    : DynStrings.Supplement.fusion_merge_copy_advances_cursor
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T19:38:04.527626+00:00
-- url     : https://prove2.me/theorems/a706f24e-f071-5998-9238-d3f76796102a
-- title:
--   One cursor advance in an incremental fusion-node merge
-- statement:
--   Copying the least unseen record places exactly that record in the union of copied prefixes and drops the number of unseen records by one. The other source remains at its prior cursor.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.2. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

theorem DynStrings.Supplement.fusion_merge_copy_advances_cursor
    {α : Type} [DecidableEq α] (key : α → ℕ) (source other : Finset α)
    (cursor otherCursor : ℕ) (item : α)
    (hItem : item ∈ source) (hOther : item ∉ other) (hCursor : cursor ≤ key item)
    (hNext : ∀ a ∈ source, cursor ≤ key a → key a ≤ key item → a = item) :
    source.filter (fun a => key a < key item + 1) ∪ other.filter (fun a => key a < otherCursor) =
      insert item (source.filter (fun a => key a < cursor) ∪ other.filter (fun a => key a < otherCursor)) ∧
    (source.filter (fun a => key item + 1 ≤ key a) ∪ other.filter (fun a => otherCursor ≤ key a)).card =
      (source.filter (fun a => cursor ≤ key a) ∪ other.filter (fun a => otherCursor ≤ key a)).card - 1 := by
  sorry
