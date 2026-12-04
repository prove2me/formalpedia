-- Prove2me | Theorems.hex_bd.hex_b8.Thm_LefebvreLemmas_graph_nordhaus_gaddum_product
-- name    : LefebvreLemmas.graph_nordhaus_gaddum_product
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.961457+00:00
-- url     : https://prove2.me/theorems/bdb81249-c116-5c51-ae20-c34361897161
-- title:
--   Nordhaus gaddum product
-- statement:
--   Let $G$ be a finite simple graph on $n$ vertices with complement $\overline{G}$. If $G$ has a proper $k$-colouring and $\overline{G}$ has a proper $l$-colouring, then $n \le k\,l$. In particular $\chi(G)\,\chi(\overline{G}) \ge n$.
--
--   (The map $v \mapsto (c(v), c'(v))$ is injective, since two distinct vertices are adjacent in $G$ or in $\overline{G}$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   E. A. Nordhaus and J. W. Gaddum, On complementary graphs, Amer. Math. Monthly 63 (1956), 175-177 (the lower bound chi(G) chi(complement G) >= n).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Nordhaus–Gaddum, product lower bound.** If a finite simple graph `G` on `n` vertices has a
proper `k`-colouring and its complement has a proper `l`-colouring, then `n ≤ k · l`; hence
`χ(G) · χ(Gᶜ) ≥ n`. -/
theorem graph_nordhaus_gaddum_product {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k l : ℕ} (C : G.Coloring (Fin k)) (D : Gᶜ.Coloring (Fin l)) :
    Fintype.card V ≤ k * l := by
  sorry

end LefebvreLemmas
