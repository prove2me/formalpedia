-- Prove2me | Theorems.hex_88.hex_37.Thm_NetworkEquilibriumCLS_LinearNash_NetEOL_lag_nash
-- name    : NetworkEquilibriumCLS.LinearNash.NetEOL.lag_nash
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:47.272053+00:00
-- url     : https://prove2.me/theorems/8837f8d1-57e2-5595-a6f5-2f0a50ca0c9b
-- title:
--   Exact KKT points of the box Lagrangian with interior multipliers are Nash equilibria
-- statement:
--   Let $G$ be a valid linear network congestion game, let $B>0$, and let $w=(x,\tilde\pi)$ be an exact KKT point of the box Lagrangian $q_B$ such that every multiplier coordinate lies in $(0,1)$. Then each $x_i$ is a unit $s_i$–$t_i$ flow, and every path in its support is a cheapest path for player $i$.
--
--   Precisely, let $a$ be a sparse answer such that, for every player $i$:
--
--   1. every entry of $a_i$ is a simple $s_i$–$t_i$ path with nonnegative weight;
--   2. the weights sum to $1$;
--   3. for every edge $e$, the total weight of the paths of $a_i$ through $e$ is at most $x_{ie}$.
--
--   Then $a$ is a valid answer: the product distribution it describes is an exact mixed Nash equilibrium.
--
--   Indeed, interior multipliers force $Ax_i=b_i$. The KKT conditions in the flow coordinates say that for the reduced costs $r_{ie}=c^i_e+\pi_i(\mathrm{tail}\,e)-\pi_i(\mathrm{head}\,e)$ we have $\sum_er_{ie}(\chi_P-x_i)_e\ge0$ for every simple path $P$. Hence every path costs at least $c^i\cdot x_i$, where $c^i_e=\alpha_e(1+\sum_{j\ne i}x_{je})$. Comparing with the decomposition shows that all paths of $a_i$ are cheapest and that the leftover flow uses only edges with $\alpha_e=0$, where it does not affect anyone's cost.
-- source:
--   Membership of linear network congestion games in PPAD, cited in §5 (Proof of Theorem 5.1: 'Membership in CLS is known from existing results [Daskalakis–Papadimitriou 2011; Filos-Ratsikas–Hansen–Høgh–Hollender 2024]') of the mission paper; exact rounding after Etessami–Yannakakis 2010 as in FGHS25 Lemma A.1

import Mathlib
import Definitions.hex_a0.hex_b7.Def_NetworkEquilibriumCLS_LinearNash_NetEOL

namespace NetworkEquilibriumCLS.LinearNash.NetEOL

theorem lag_nash (G : Network) (hG : NetworkValid G) (B : ℚ) (hB : 0 < B)
    (w : Fin (G.players * G.edges + G.players * G.vertices) → ℚ)
    (hw : QuadraticKKT (lagQuad G B) (fun k => (w k : ℝ)))
    (hint : ∀ i v, 0 < w (pIdx G i v) ∧ w (pIdx G i v) < 1)
    (a : SparseAnswer G)
    (ha : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1 ∧
      ∀ e : Fin G.edges,
        (((a i).filter (fun en => decide (e.val ∈ en.1))).map Prod.snd).sum ≤ w (lxIdx G i e)) :
    SparseAnswerValid G a := by sorry

end NetworkEquilibriumCLS.LinearNash.NetEOL
