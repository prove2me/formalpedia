-- Prove2me | Theorems.hex_68.hex_e6.Thm_DynApproxIdx_Main_dynamic_paired_errata_report
-- name    : DynApproxIdx.Main.dynamic_paired_errata_report
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-17T23:21:11.067403+00:00
-- url     : https://prove2.me/theorems/68e65f98-c929-5564-b774-96c63f356894
-- title:
--   Paired errata reporting over the ready dyadic cover
-- statement:
--   Fix a live set of immutable record IDs after n insertions and the delayed dyadic cover of insertion ordinals. For each ready block, assume that its original catalog contains each original ID once and contains all live IDs in the block. For each error budget, assume the two static sides return exact terminal ranges under their respective distance functions and satisfy the indicated lookup, range-count, and per-ID multiplicity bounds. For each split i, k−i, form the same-ID cross product of stored terminal ranks. Assume each rectangle oracle returns the distinct ordinals of exactly the live points in its rectangle. Let d bound the product of the two per-ID multiplicities at every split.
--
--   Reading the record IDs of those actual point reports across the cover and all k+1 splits gives a permutation of the semantic crossed stream. Removing duplicates reports each live ID with left distance plus right distance at most k exactly once. Each ID occurs at most (k+1)d times in the raw stream, so its length is at most (k+1)d times the number of distinct matches. The sum of static lookups, fixed per-rectangle charges, and per-point report charges is bounded by the number-of-blocks bound 3⌈log₂(n+1)⌉+2 times the sum of the per-split setup bounds, plus the per-point charge times the actual raw length.
-- source:
--   Charalampopoulos, Ellert, Radoszewski, Dynamic Approximate Text Indexing, manuscript §7.2 (Fully Dynamic k-Errata for Nesting Queries) and Fact 8.3 (range reporting under deletions).

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction

open DynApproxIdx.Main DynApproxIdx.Main.DynamicPairedQuery
open DynApproxIdx.Main.PairedStaticRectangles (Interval points livePoints)
open DynApproxIdx.Main.DelayedDyadicCover (liveCatalogs)

theorem DynApproxIdx.Main.dynamic_paired_errata_report
    {n k d rect unit : ℕ} {live : Finset ℕ} {ordinal : ℕ → ℕ}
    {catalog : Finset ℕ → StaticShard}
    {report : ℕ → Finset ℕ → Interval → Interval → List ℕ}
    {left right queryL queryR rangeL rangeR multL multR : ℕ → ℕ}
    (inserted : ∀ id ∈ live, ordinal id < n)
    (hshards : ∀ b ∈ liveCatalogs n live ordinal,
      (catalog b).ids.Nodup ∧ (∀ id ∈ b, id ∈ (catalog b).ids) ∧
      SideContract (catalog b).ids k (catalog b).left left queryL rangeL multL ∧
      SideContract (catalog b).ids k (catalog b).right right queryR rangeR multR)
    (hd : ∀ i ≤ k, multL i * multR (k-i) ≤ d)
    (horacle : ∀ i ≤ k, ∀ b ∈ liveCatalogs n live ordinal,
      let sh := catalog b
      let pts := points sh.ids (sh.left.ranks i) (sh.right.ranks (k-i))
      ∀ l ∈ sh.left.ranges i, ∀ r ∈ sh.right.ranges (k-i), (report i b l r).Nodup ∧
        ∀ j, j ∈ report i b l r ↔ j ∈ inRect pts
          (livePoints pts (b : Set ℕ)) l.1 l.2 r.1 r.2) :
    let catalogs := liveCatalogs n live ordinal
    let hits := live.filter (fun id => left id + right id ≤ k)
    let oracle := raw catalogs k (crossedOracleOutput catalog report k)
    let actualCost := fun i b =>
      let sh := catalog b
      sh.left.lookup i + sh.right.lookup (k-i) +
        rect * ((sh.left.ranges i).length * (sh.right.ranges (k-i)).length) +
        unit * (crossedOracleOutput catalog report k i b).length
    oracle.Perm (raw catalogs k (crossedOutput catalog k)) ∧
      oracle.dedup.Nodup ∧ oracle.dedup.toFinset = hits ∧
      (∀ id, oracle.count id ≤ (k+1)*d) ∧
      oracle.length ≤ (k+1)*d*hits.card ∧
      ((List.range (k+1)).map (fun i => (catalogs.map (actualCost i)).sum)).sum ≤
        (3*Nat.clog 2 (n+1)+2)*((List.range (k+1)).map
          (budgetHead queryL queryR rangeL rangeR rect k)).sum + unit*oracle.length := by sorry
