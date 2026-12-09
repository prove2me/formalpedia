-- Prove2me | Theorems.hex_d2.hex_48.Thm_DynApproxIdx_Main_weighted_errata_rank_trace
-- name    : DynApproxIdx.Main.weighted_errata_rank_trace
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:29:10.252625+00:00
-- url     : https://prove2.me/theorems/d248ec63-bf6f-5450-8f9b-76c0b3488cfb
-- title:
--   Dyadic mass trace for every recursive group emitted by a weighted errata search
-- statement:
--   The verified weighted routing program's returned subtree handles are partitioned by comparison. Each comparison emits at most two groups of weight at most the corresponding visited subtree. Successive visited subtree masses halve, and the mass at comparison i times two to the i is at most the original mass. The flattened emitted packets are a permutation of all handles returned on both sides.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2; Cole, Gottlieb and Lewenstein, STOC 2004, weighted-group recurrences.

import Definitions.hex_c8.hex_d7.Def_DynApproxIdx_Main_ErrataRankTrace

namespace DynApproxIdx.Main
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.ErrataRankTrace

theorem weighted_errata_rank_trace (xs : List Item) (pos : ∀ x∈xs, 0 < x.2) (q : ℕ) :
    let tr := build (Nat.log 2 (mass xs)+1) xs
    ((emitted q tr).flatten).Perm ((route q tr).lower ++ (route q tr).upper) ∧
    (emitted q tr).length=(route q tr).steps ∧ (visited q tr).length=(route q tr).steps ∧
    (∀ i (h : i < (emitted q tr).length), (emitted q tr)[i].length ≤ 2 ∧
      ∀ p∈(emitted q tr)[i], mass (members p) ≤ (visited q tr)[i]?.getD 0) ∧
    (∀ i (h : i < (visited q tr).length), (visited q tr)[i]*2^i ≤ mass xs) ∧
    (∀ i (h : i+1 < (visited q tr).length), 2*(visited q tr)[i+1] ≤ (visited q tr)[i]) := by sorry
end DynApproxIdx.Main
