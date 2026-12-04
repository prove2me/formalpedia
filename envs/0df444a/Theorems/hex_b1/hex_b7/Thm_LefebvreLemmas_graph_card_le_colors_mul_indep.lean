-- Prove2me | Theorems.hex_b1.hex_b7.Thm_LefebvreLemmas_graph_card_le_colors_mul_indep
-- name    : LefebvreLemmas.graph_card_le_colors_mul_indep
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:46.680015+00:00
-- url     : https://prove2.me/theorems/b1b7453f-b27a-5d7d-9caa-136f18ac8018
-- title:
--   Card le colors mul indep
-- statement:
--   Let $G$ be a finite simple graph on $n$ vertices admitting a proper colouring with $k$ colours, and suppose every independent set of $G$ has at most $a$ vertices. Then $n \le k\,a$.
--
--   (The colour classes are independent sets partitioning $V$.) Equivalently, $\chi(G)\,\alpha(G) \ge n$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (colour classes are independent sets; see e.g. the bound chi(G) >= n/alpha(G) in any graph theory textbook)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Colour classes are independent: `n ≤ χ(G) · α(G)`.** If a finite simple graph has a proper
colouring with `k` colours and every independent set has at most `a` vertices, then the graph has
at most `k · a` vertices. -/
theorem graph_card_le_colors_mul_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k a : ℕ} (C : G.Coloring (Fin k))
    (hα : ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ a) :
    Fintype.card V ≤ k * a := by
  sorry

end LefebvreLemmas
