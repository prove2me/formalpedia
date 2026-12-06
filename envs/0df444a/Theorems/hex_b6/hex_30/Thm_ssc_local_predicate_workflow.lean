-- Prove2me | Theorems.hex_b6.hex_30.Thm_ssc_local_predicate_workflow
-- name    : ssc_local_predicate_workflow
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:59.135582+00:00
-- url     : https://prove2.me/theorems/b6304c68-3e11-54d7-ba17-cead1371c6af
-- title:
--   A callable contraction solver for local constraints
-- statement:
--   The contraction machine for a network of polynomial word predicates can be used as a subroutine with the same subexponential exponent and polynomial space.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 2 and Appendix A

import Definitions.hex_24.hex_95.Def_SscBranchWords
import Definitions.hex_9d.hex_ad.Def_SscGraphBuffers
import Definitions.hex_6d.hex_9d.Def_SscNativeTask
import Definitions.hex_97.hex_e2.Def_SscPacketTermRun
import Definitions.hex_be.hex_8f.Def_SscPredicateNetwork
import Definitions.hex_34.hex_82.Def_SscRootWorkflow
import Definitions.hex_10.hex_fa.Def_SscVisitClock
open Ssc Ssc.D1 Ssc.PredicateVertex Ssc.TapeTask

theorem ssc_local_predicate_workflow (b : Predicate) (G : PredicateVertex.Gate b) (C D : ℕ) (positive : 0<C) :
    ∃P : TapeTask.Program,∃e c : ℕ,0<c ∧ ∀(I : D1.Input) (ctx : List Bool) (B : ℕ),
      Admissible C D I → I.ell=1 → 2≤B → ctx.length≤B →
      I.s+(D1.encode I).length+2≤B → (NativeStack.bodyBits (D1.encode I)).length≤B →
      let fee := 2^⌈(c:ℝ)*cspExponent I.s⌉₊
      Executes P e B fee (threeWords ctx (NativeStack.bodyBits (D1.encode I)) [])
        (threeWords ctx (PascalTape.digit I.prec (PredicateNetwork.count b I)) []) := by sorry
