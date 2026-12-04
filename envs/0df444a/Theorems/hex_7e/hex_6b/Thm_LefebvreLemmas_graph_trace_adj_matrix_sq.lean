-- Prove2me | Theorems.hex_7e.hex_6b.Thm_LefebvreLemmas_graph_trace_adj_matrix_sq
-- name    : LefebvreLemmas.graph_trace_adj_matrix_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.485484+00:00
-- url     : https://prove2.me/theorems/7e6be1c2-0a0b-5497-b3ae-bff4a708b7ab
-- title:
--   Trace adj matrix sq
-- statement:
--   Let $G$ be a finite simple graph with adjacency matrix $A$ over a (not necessarily commutative or associative) semiring $R$. Then $\operatorname{tr}(A^2) = 2\,|E(G)|$.
--
--   (The diagonal entry $(A^2)_{vv}$ equals $\deg(v)$; apply the handshake lemma.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (standard spectral graph theory fact: tr A^2 = 2|E|)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Trace of the squared adjacency matrix.** For a finite simple graph with adjacency matrix `A`
(over any non-associative semiring `R`), `tr(A²) = 2 |E(G)|`: the diagonal entry `(A²)_{vv}` is
the degree of `v`. -/
theorem graph_trace_adj_matrix_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [NonAssocSemiring R] :
    Matrix.trace (G.adjMatrix R * G.adjMatrix R) = 2 * (G.edgeFinset.card : R) := by
  sorry

end LefebvreLemmas
