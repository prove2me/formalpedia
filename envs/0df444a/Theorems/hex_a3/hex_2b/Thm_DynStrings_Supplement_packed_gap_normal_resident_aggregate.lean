-- Prove2me | Theorems.hex_a3.hex_2b.Thm_DynStrings_Supplement_packed_gap_normal_resident_aggregate
-- name    : DynStrings.Supplement.packed_gap_normal_resident_aggregate
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-16T17:49:50.921907+00:00
-- url     : https://prove2.me/theorems/a32b706e-7b1a-5525-b6b0-40e4246fc9ee
-- title:
--   Resident charge of a three-level packed gap directory
-- statement:
--   Consider normal pages at the three levels of a packed Word-RAM gap directory for a dense prefix of indexed entries. Each normal slot at a level represents a fixed span of entry ranks. A slot is live when its first rank is in the prefix. Assume disjoint physical page footprints, a resident charge of at most 52 times one plus the live slot count per page, and at most one empty page per level. The total resident charge of these footprints is at most 312 times the number of indexed entries plus 156 words.
-- source:
--   A supporting Word-RAM resident-space bound for the packed order dictionaries in Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Theorem 6.1.

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open DynStrings.Supplement
open scoped BigOperators

theorem DynStrings.Supplement.packed_gap_normal_resident_aggregate
    {w : ℕ} (m : Mem w) (count : ℕ)
    (pages : Fin 3 → Finset ℕ) (blocks : Fin 3 → ℕ → Finset ℕ) (emptyPage : Fin 3 → ℕ)
    (withinLevel : ∀ level, Set.PairwiseDisjoint (↑(pages level)) (blocks level))
    (acrossLevels : Pairwise fun a b => Disjoint ((pages a).biUnion (blocks a)) ((pages b).biUnion (blocks b))) :
    let live (level : Fin 3) (i : ℕ) :=
      min (2 ^ w - 1) ((count - i * (2 ^ w * (2 ^ w) ^ level.val) + (2 ^ w) ^ level.val - 1) / (2 ^ w) ^ level.val)
    let charge (a : ℕ) := match m.heap a with
      | none => 0
      | some B => if B.callerOwned then 0 else B.size + 1
    (∀ level i, i ∈ pages level → (∑ a ∈ blocks level i, charge a) ≤ 52 * (live level i + 1)) →
    (∀ level i, i ∈ pages level → i ≠ emptyPage level → 0 < live level i) →
    (∑ a ∈ (Finset.univ : Finset (Fin 3)).biUnion (fun level => (pages level).biUnion (blocks level)),
      charge a) ≤ 312 * count + 156 := by
  sorry
