-- Prove2me | Theorems.hex_71.hex_5a.Thm_ssc_predicate_network_solver
-- name    : ssc_predicate_network_solver
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:59.323365+00:00
-- url     : https://prove2.me/theorems/715ab0d1-278e-583a-9328-a0cbc2a63b07
-- title:
--   A machine for networks of local predicates
-- statement:
--   For an admissible network the proved D.1 machine computes the residue of the satisfying assignment count within the quantitative contraction time and space bounds.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 2

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_be.hex_8f.Def_SscPredicateNetwork
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.PredicateVertex

theorem ssc_predicate_network_solver (b : Predicate) (G : PredicateVertex.Gate b) (C D : ℕ) (positive : 0<C) :
    ∃q,∃M : Machine q,∃c p : ℕ,0<c ∧ ∀I : D1.Input,Admissible C D I → I.ell=1 →
      let w := D1.encode I
      let N := I.s+w.length+2
      ∃t,HaltsUsing M w (fun out=>out=PascalTape.digit I.prec (PredicateNetwork.count b I)) t (N^p) ∧
        (t:ℝ)≤(N:ℝ)^p*(2:ℝ)^((c:ℝ)*cspExponent I.s) := by sorry
