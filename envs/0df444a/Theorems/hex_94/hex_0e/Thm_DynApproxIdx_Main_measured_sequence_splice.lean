-- Prove2me | Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
-- name    : DynApproxIdx.Main.measured_sequence_splice
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:34:41.3253+00:00
-- url     : https://prove2.me/theorems/940ee0e5-45ad-57ad-b9dd-b2fcbd854261
-- title:
--   Balanced measured sequences with rank splitting and contiguous replacement
-- statement:
--   A concrete two–three tree joins along one spine, splits at token rank, and splices arbitrary replacement sequences. All operations preserve balance and cached measurements. Each rank split has a checked count of at most 4(h+1)^2 spine or descent steps, including the actual sibling joins. The height h satisfies 2^h ≤ leaf count ≤ 3^h.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, maintaining the searchable sequence of tokens at each parse level.

import Definitions.hex_b7.hex_a3.Def_DynApproxIdx_Main_MeasuredSequence

namespace DynApproxIdx.Main
open DynApproxIdx.Main.MeasuredSequence

theorem measured_sequence_splice (α β : Type) (o : Ops α β) (M : List α → β) (one : ∀ x, M [x]=o.single x)
    (add : ∀ a b, M (a++b)=o.combine (M a) (M b)) :
    (∀ (xs repl : Seq α β) (i n : ℕ), Sound o xs → Sound o repl →
      Sound o (splice o xs i n repl) ∧
      flatten (splice o xs i n repl)=(flatten xs).take i++flatten repl++((flatten xs).drop i).drop n) ∧
    ∀ (h : ℕ) (t : Tree α β), Good o h t →
      t.measure=M t.contents ∧ t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h ∧
      ∀ n, let z := split o t n
        Sound o z.1 ∧ Sound o z.2 ∧ flatten z.1=t.contents.take n ∧ flatten z.2=t.contents.drop n ∧
          splitCost o t n ≤ 4*(h+1)^2 := by sorry
end DynApproxIdx.Main
