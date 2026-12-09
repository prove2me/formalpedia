-- Prove2me | Theorems.hex_58.hex_fa.Thm_DynApproxIdx_Main_indexed_two_sided_edit_nesting
-- name    : DynApproxIdx.Main.indexed_two_sided_edit_nesting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:20:05.8025+00:00
-- url     : https://prove2.me/theorems/58faaada-6fcc-516f-bcc0-3f7a3152be4c
-- title:
--   Two-sided edit nesting with explicit terminal coordinates, rectangles and deletions
-- statement:
--   Given distinct dictionary identifiers carrying a pair of words, prepare the point sets for all edit-budget splits independently of the query. The resulting rectangle queries project precisely the live identifiers for which two prefixes have summed edit distance within budget. The complete sequence deleting the physical copies of one identifier is valid and removes exactly that identifier's copies. Across all split planes each identifier contributes at most (k+1)3^k rectangle incidences.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, proof of Corollary 6.10 (edit-distance nesting; the left handle is supplied in reverse orientation).

import Definitions.hex_78.hex_1f.Def_DynApproxIdx_Main_NestingEditRectangles

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.NestingEdits DynApproxIdx.Main.IndexedErrata DynApproxIdx.Main.TerminalPairs DynApproxIdx.Main.ErrataDivergence PMEdits.Main

theorem indexed_two_sided_edit_nesting (ids : List ℕ) (unique : ids.Nodup) (live : Set ℕ) (left right : ℕ → Word)
    (m k : ℕ) (p q : Word) (hp : p.length ≤ m) (hq : q.length ≤ m) :
    (∀ id, id ∈ query ids live left right m k p q ↔
      id∈ids ∧ id∈live ∧ ∃ x ≤ (left id).length, ∃ y ≤ (right id).length,
        ed p ((left id).take x) + ed q ((right id).take y)  ≤  k) ∧
    (∀ i id, id∈live →
      let pts := plane ids left right m k i
      RRValidFrom (active pts live) ((copyIndices pts id).map RROp.del) ∧
      ((copyIndices pts id).map RROp.del).foldl (fun (T : Set ℕ) op => op.apply T) (active pts live) =
        active pts (live \ {id})) ∧
    (∀ id, ∑ i ∈ Finset.range (k+1), (rowHits
      (coords i m (dictionary ids left) id) (coords (k-i) m (dictionary ids right) id)
      (windows i m (dictionary ids left) p) (windows (k-i) m (dictionary ids right) q)).card  ≤ 
        (k+1)*3^k) := by sorry
end DynApproxIdx.Main
