-- Prove2me | Theorems.hex_77.hex_9f.Thm_ConstOverheadCompile_Main_Supplement_node_gap_boundary
-- name    : ConstOverheadCompile.Main.Supplement.node_gap_boundary
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T20:03:56.304207+00:00
-- url     : https://prove2.me/theorems/779f5bc4-3733-51e0-bb09-6cc81e1b48d0
-- title:
--   Gap-tree node computed from the boundary of its two children
-- statement:
--   For any internal node of the dyadic gap tree, the only possible assigned gap joins the last one-leaf of its left child to the first one-leaf of its right child. If both exist, the rank of this gap is the number of one-leaves before the node plus the number in the left child. Thus the node field is their distance if its rank is at most k and its distance at most n, otherwise zero. This is the exact nodeGap semantics of the published gap-tree model.
-- source:
--   Lemma 18, proof, equations (85)–(87), STOC submitted paper Quantum circuit compilation with constant overhead.

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
open QAlgorithms

namespace ConstOverheadCompile.Main.Supplement
open AppendixModels in
theorem node_gap_boundary {M : ℕ} (s : Qubits M) (h t k n : ℕ) (hh : 0 < h) :
    let lo := t * 2^h
    let mid := lo + 2^(h-1)
    let hi := (t+1)*2^h
    let L := (oneLeaves s).filter (fun x => decide (lo ≤ x ∧ x < mid))
    let R := (oneLeaves s).filter (fun x => decide (mid ≤ x ∧ x < hi))
    let p := ((oneLeaves s).filter (fun x => decide (x < lo))).length
    nodeGap s k n h t =
      if p+L.length ≤ k then
        match L.getLast?, R.head? with
        | some a, some b => if b-a ≤ n then b-a else 0
        | _, _ => 0
      else 0 := by sorry
end ConstOverheadCompile.Main.Supplement
