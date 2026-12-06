-- Prove2me | Theorems.hex_c5.hex_64.Thm_ssc_ham_membership_counter
-- name    : ssc_ham_membership_counter
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:29.638834+00:00
-- url     : https://prove2.me/theorems/c5644767-7b5d-5446-b99e-4359200f118b
-- title:
--   Actual tape enumeration of Hamiltonicity boundary candidates
-- statement:
--   For a queried set of j edges, the physical counter visits the binary encoding of every coloring and every j-edge competitor. The parser recovers the ordered color values and edge indices. The full scan uses at most (3w+4)2^w+1 transitions and w+2 cells for w at most 2j(floor(log2 n)+1)+j(floor(log2 m)+1).
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, boundary and competitor enumeration, p. 12

import Definitions.hex_a8.hex_b5.Def_SscHamSearchWord

open Ssc Ssc.HamCuts

theorem ssc_ham_membership_counter {m n : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin m)) :
    let U := terminals src dst S
    let w := U.card*(n.log2+1)+S.card*(m.log2+1)
    w ≤ 2*S.card*(n.log2+1)+S.card*(m.log2+1) ∧
    (∀ (c : U→U) (T : Finset (Fin m)), T.card=S.card →
      let word := searchWord U c T
      let head := readFields (n.log2+1) U.card word
      head.1=colorValues U c ∧ readFields (m.log2+1) T.card head.2=(edgeValues T,[]) ∧
      ∃ t≤1+(3*w+4)*bitsValue word, after assignmentCounter (counterInput w) t=some (counterVisit word)) ∧
    (∃ t≤(3*w+4)*2^w+1, HaltsUsing assignmentCounter (counterInput w) (fun out=>out=[]) t (w+2)) := by sorry
