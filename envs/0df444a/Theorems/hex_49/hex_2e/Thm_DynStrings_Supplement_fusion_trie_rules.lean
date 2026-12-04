-- Prove2me | Theorems.hex_49.hex_2e.Thm_DynStrings_Supplement_fusion_trie_rules
-- name    : DynStrings.Supplement.fusion_trie_rules
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T23:31:02.344226+00:00
-- url     : https://prove2.me/theorems/492e2c1e-c153-5cbd-b97d-b53570cd7c0d
-- title:
--   Compressed-trie matching, rank correction, and insertion
-- statement:
--   A nonempty finite set of integer keys has a unique matching compressed-trie row for every query. If its key differs from the query, a second match after clearing or setting the bits below the highest differing bit gives the successor or predecessor rank. Inserting a fresh key only adds care tests in the discrepancy column of old rows from the appropriate prefix block. The new row also inherits its match’s care tests from higher columns.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Section 2, Lemma 1, and Section 3.1. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_51.hex_7b.Def_DynStrings_Supplement_FusionTrie

open DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_trie_rules :
  (∀ (keys : Finset ℕ) (query : ℕ), keys.Nonempty → ∃! key, Matches keys query key) ∧
  (∀ (keys : Finset ℕ) (query first answer : ℕ), Matches keys query first →
    query < first → Matches keys (clearBelow query (branchBit query first)) answer →
    keyRank keys query = keyRank keys answer) ∧
  (∀ (keys : Finset ℕ) (query first answer : ℕ), Matches keys query first →
    first < query → Matches keys (setBelow query (branchBit query first)) answer →
    keyRank keys query = keyRank keys answer + 1) ∧
  (∀ (keys : Finset ℕ) (query first key bit : ℕ), Matches keys query first →
    query ∉ keys → key ∈ keys →
    (Cares (insert query keys) key bit ↔ Cares keys key bit ∨
      (bit = branchBit query first ∧ agreeAbove first key (branchBit query first)))) ∧
  (∀ (keys : Finset ℕ) (query first bit : ℕ), Matches keys query first →
    query ∉ keys →
    (Cares (insert query keys) query bit ↔ bit = branchBit query first ∨
      (branchBit query first < bit ∧ Cares keys first bit))) := by
  sorry
