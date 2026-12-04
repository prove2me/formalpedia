-- Prove2me | Theorems.hex_d5.hex_30.Thm_LefebvreLemmas_graph_exists_degree_ge_average
-- name    : LefebvreLemmas.graph_exists_degree_ge_average
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.886915+00:00
-- url     : https://prove2.me/theorems/d530534d-3f39-54f1-93ea-699c3440d89b
-- title:
--   Exists degree ge average
-- statement:
--   Let $G$ be a finite simple graph on $n \ge 1$ vertices with $e$ edges. Then there are vertices $v, w$ with
--   $$\deg(w) \le \frac{2e}{n} \le \deg(v).$$
--   (The average degree is $2e/n$ by the handshake lemma.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (handshake lemma and averaging)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Some vertex has at least, and some at most, the average degree.** A nonempty finite simple
graph on `n` vertices with `e` edges has a vertex `v` with `deg v ≥ 2e/n` and a vertex `w` with
`deg w ≤ 2e/n`. -/
theorem graph_exists_degree_ge_average {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ v, 2 * G.edgeFinset.card ≤ Fintype.card V * G.degree v) ∧
      ∃ w, Fintype.card V * G.degree w ≤ 2 * G.edgeFinset.card := by
  sorry

end LefebvreLemmas
