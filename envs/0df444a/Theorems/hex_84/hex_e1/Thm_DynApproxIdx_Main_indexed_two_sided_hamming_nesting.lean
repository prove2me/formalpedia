-- Prove2me | Theorems.hex_84.hex_e1.Thm_DynApproxIdx_Main_indexed_two_sided_hamming_nesting
-- name    : DynApproxIdx.Main.indexed_two_sided_hamming_nesting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:29:25.127777+00:00
-- url     : https://prove2.me/theorems/84e1caa8-81d1-5f7c-b451-ce3d6e0ccbdc
-- title:
--   Two-sided Hamming nesting on explicit deletion-only point sets
-- statement:
--   The concrete rectangle queries on the prepared coordinate planes report precisely the live identifiers whose two dictionary words have sufficiently long prefixes of summed Hamming distance at most k. Deleting the stored physical point indices of one identifier is valid and removes exactly that ID. A uniquely assigned identifier generates at most k+1 incidences over all budget splits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, proof of Corollary 6.10, substitution-only nesting queries.

import Definitions.hex_57.hex_35.Def_DynApproxIdx_Main_NestingSubstitutionRectangles

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NestingEdits DynApproxIdx.Main.NestingSubstitutions DynApproxIdx.Main.SubstitutionCoordinates DynApproxIdx.Main.TerminalPairs DynApproxIdx.Main.ErrataDivergence HammingSumset729.Approximation

theorem indexed_two_sided_hamming_nesting (ids : List ℕ) (unique : ids.Nodup) (live : Set ℕ) (left right : ℕ → Word)
    (m k : ℕ) (p q : Word) (hp : p.length ≤ m) (hq : q.length ≤ m) :
    (∀ id, id ∈ queryH ids live left right m k p q ↔
      id∈ids ∧ id∈live ∧ p.length ≤ (left id).length ∧ q.length ≤ (right id).length ∧
        distance p ((left id).take p.length) + distance q ((right id).take q.length) ≤ k) ∧
    (∀ i id, id∈live →
      let pts := planeH ids left right m k i
      RRValidFrom (active pts live) ((copyIndices pts id).map RROp.del) ∧
      ((copyIndices pts id).map RROp.del).foldl (fun (T : Set ℕ) op => op.apply T) (active pts live) =
        active pts (live \ {id})) ∧
    (∀ id, ∑ i ∈ Finset.range (k+1), (rowHits
      (coordsH i m (dictionary ids left) id) (coordsH (k-i) m (dictionary ids right) id)
      (windowsH i m (dictionary ids left) p) (windowsH (k-i) m (dictionary ids right) q)).card ≤ k+1) := by sorry
end DynApproxIdx.Main
