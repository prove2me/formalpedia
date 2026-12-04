-- Prove2me | Theorems.hex_bc.hex_b5.Thm_DynStrings_Supplement_needed_pair_iff_resident_parent_slot_counts
-- name    : DynStrings.Supplement.needed_pair_iff_resident_parent_slot_counts
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-04T18:12:02.471011+00:00
-- url     : https://prove2.me/theorems/bcb5c017-ba55-507b-80e0-4c8ea2329c58
-- title:
--   Needed order entries from live parent-slot counts
-- statement:
--   An order entry for a symbol is needed exactly at an even active round after its creation and no later than the creation round of a live parent record holding one of its child slots. Live parent records are deduplicated across the current collection. A run contributes one owned child slot and a tuple contributes all of its slots, including repeated references.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 7.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs

open DynStrings DynStrings.Supplement

theorem DynStrings.Supplement.needed_pair_iff_resident_parent_slot_counts {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt)
    (W : Multiset (List α)) (A : StrSym α) (k : ℕ) :
    (A, k) ∈ neededPairs lt W ↔
      Even k ∧ 2 ≤ k ∧ Active k A ∧ A.cr < k ∧
        ∃ r, k ≤ r ∧ 0 < ∑ P ∈ W.toFinset.biUnion (grammar lt),
          if P.cr = r then
            (match P with
              | .term _ => []
              | .run child _ => [child]
              | .tuple children => children).count A
          else 0 := by sorry
