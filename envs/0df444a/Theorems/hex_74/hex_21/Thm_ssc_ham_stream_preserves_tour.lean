-- Prove2me | Theorems.hex_74.hex_21.Thm_ssc_ham_stream_preserves_tour
-- name    : ssc_ham_stream_preserves_tour
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:42:54.884677+00:00
-- url     : https://prove2.me/theorems/74215169-c1c1-52b6-b076-7f7b815b1e89
-- title:
--   Hamiltonian cycles in the actual sparse stream
-- statement:
--   The actual list has the stated number and size bounds, and contains a Hamiltonian restriction exactly when the original graph is Hamiltonian.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1

import Definitions.hex_18.hex_52.Def_SscArcLabels
import Definitions.hex_34.hex_01.Def_SscHamCheckRun
import Definitions.hex_10.hex_97.Def_SscHamStream
open Ssc Ssc.HamCuts Ssc.HamStream

theorem ssc_ham_stream_preserves_tour {n m : ℕ} (src dst : Fin m→Fin (n+1)) (G : Finset (Fin m)) :
    let v := n+1
    let xs := parts src dst G (ell v) (limit v m)
    xs.length<(d v m)^(ell v) ∧ (∀C∈xs,(C∩G).card<2*ell v*d v m) ∧
      (Hamiltonian (graphOf src dst G) ↔ ∃C∈xs,Hamiltonian (graphOf src dst (C∩G))) := by sorry
