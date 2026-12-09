-- Prove2me | Theorems.hex_6c.hex_00.Thm_DynApproxIdx_Main_measured_sequence_relabelling
-- name    : DynApproxIdx.Main.measured_sequence_relabelling
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:31:44.24001+00:00
-- url     : https://prove2.me/theorems/6c0012d3-0ecf-5eb5-a44c-431c06f81566
-- title:
--   Persistent joins, rank splits, splices and their exact operation counts commute with changing leaf and measure labels
-- statement:
--   The same physical balanced tree can carry a second, independent measure over relabelled leaf data. Recomputing those measures preserves all heights, counts, ordered contents and balance proofs. Joining, splitting at any rank, and replacing any interval commute with the correspondence exactly, including their charged spine and split work. The correspondence is unchanged by extending the leaf decoder away from the symbols actually present.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, maintaining several physical measurements on shared sequence topology.

import Definitions.hex_60.hex_5c.Def_DynApproxIdx_Main_MeasuredSequenceRelabelling

namespace DynApproxIdx.Main
open DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.MeasuredSequenceRelabelling

theorem measured_sequence_relabelling {α β γ δ : Type} (o : Ops α β) (p : Ops γ δ) (f : α→γ) :
    (∀ (a : Tree α β), (tree p f a).height=a.height ∧ (tree p f a).count=a.count ∧ (tree p f a).contents=a.contents.map f) ∧
    (∀ {h a}, Good o h a → Good p h (tree p f a)) ∧
    (∀ a b, tree p f (join o a b)=join p (tree p f a) (tree p f b)) ∧
    (∀ s n, both p f (divide o s n)=divide p (seq p f s) n) ∧
    (∀ a b i n, seq p f (splice o a i n b)=splice p (seq p f a) i n (seq p f b)) ∧
    (∀ a b : Seq α β,joinCost (seq p f a) (seq p f b)=joinCost a b) ∧
    (∀ a n,splitCost p (tree p f a) n=splitCost o a n) ∧
    ∀ (a : Tree α β) (g : α→γ), (∀x∈a.contents,f x=g x) → tree p f a=tree p g a := by sorry
end DynApproxIdx.Main
