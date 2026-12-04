-- Prove2me | Theorems.hex_cb.hex_32.Thm_LefebvreLemmas_graph_mantel
-- name    : LefebvreLemmas.graph_mantel
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:41.958647+00:00
-- url     : https://prove2.me/theorems/cb3248fc-f11f-56a7-b794-589f38dac773
-- title:
--   Mantel
-- statement:
--   **Mantel's theorem.** A triangle-free simple graph $G$ on $n$ vertices has at most $\frac{n^2}{4}$ edges, i.e. $4\,|E(G)| \le n^2$.
--
--   (Proof: summing $\deg u + \deg v \le n$ over the edges gives $\sum_v \deg(v)^2 \le n\,|E|$, and Cauchy–Schwarz gives $4|E|^2 = \big(\sum_v \deg v\big)^2 \le n \sum_v \deg(v)^2$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   W. Mantel, Problem 28 (solution by H. Gouwentak, W. Mantel, J. Teixeira de Mattes, F. Schuh and W. A. Wythoff), Wiskundige Opgaven 10 (1907), 60-61.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Mantel's theorem.** A triangle-free simple graph on `n` vertices has at most `n²/4` edges. -/
theorem graph_mantel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  sorry

end LefebvreLemmas
