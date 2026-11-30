-- Prove2me | Theorems.hex_bb.hex_17.Thm_GraphIsoTesting_FixedGraph_gadget_vertex_degree
-- name    : GraphIsoTesting.FixedGraph.gadget_vertex_degree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:36:38.271141+00:00
-- url     : https://prove2.me/theorems/bb1706cd-6ac4-5369-8629-54ddc0b6a676
-- title:
--   Vertex degrees of the parity graph $G_b$: 2, 13, 4, 4
-- statement:
--   Let $A\in\mathbb F_2^{m\times k}$ have row weight exactly three and column weight exactly six, and let $b\in\mathbb F_2^m$. In the parity graph $G_b$:
--   1. every variable anchor $v_i$ has degree $2$;
--   2. every value vertex $v_i^\sigma$ has degree $13$ (two assignment vertices for each of the six constraints containing variable $i$, plus the anchor);
--   3. every constraint anchor $a_j$ has degree $4$;
--   4. every assignment vertex $a_j^\alpha$ has degree $4$ (its three value vertices and its anchor).
--
--   The degrees separate the variable anchors, the value vertices and the remaining vertices, which is the basis of the role-recovery repair (Claim 3.4); the maximum degree is $d=13$.
-- source:
--   Amit Dror, A Linear Lower Bound on Testing Graph Isomorphism in the Bounded-Degree Model, STOC 2027 submission #130, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/130.pdf, p. 9, degree calculation at the end of Section 3.1

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget

namespace GraphIsoTesting.FixedGraph

theorem gadget_vertex_degree {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)
    (b : Fin m → Bit) :
    (∀ i : Fin k, vertexDegree (gadgetGraph A h b) (variableAnchor i) = 2) ∧
    (∀ (i : Fin k) (s : Bit), vertexDegree (gadgetGraph A h b) (valueVertex i s) = 13) ∧
    (∀ j : Fin m, vertexDegree (gadgetGraph A h b) (constraintAnchor j) = 4) ∧
    (∀ (j : Fin m) (a : Fin 4), vertexDegree (gadgetGraph A h b) (assignmentVertex j a) = 4) := by sorry

end GraphIsoTesting.FixedGraph
