-- Prove2me | Theorems.hex_d1.hex_b9.Thm_RandRegSparse_proposition_3_5_ge
-- name    : RandRegSparse.proposition_3_5_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:39:27.69953+00:00
-- url     : https://prove2.me/theorems/d1b90ae9-1087-537c-8328-a2d195b45d8a
-- title:
--   Proposition 3.5 for supports of size at least $np$: $P_G\{z(G,D)\ge(1-\epsilon)n\}>1-c_n(\epsilon)$
-- statement:
--   Fix $p\in(0,1)$ and $q=1-p$. There exist constants $\epsilon_0,c_1>0$ such that the following holds for every $0<\epsilon<\epsilon_0$, every
--
--   $$\delta\ge c_1\,\frac{\log\log(1/\epsilon)}{\log(1/\epsilon)},$$
--
--   every $n\ge1$, every set $V\subseteq[n]$ of active demand nodes with $|V|\ge np$, and every integer degree
--
--   $$d\ge(1+\delta)\,\frac{\log(1/\epsilon)}{\log(1/q)} .$$
--
--   Let $D=\mathbf 1_V/p$ be the scaled Bernoulli demand realization with support $V$ (each active node demands $1/p$, the others $0$), and let $G\sim\mathcal G(n,n,d)$ be the random $d$-regular bipartite graph. Then
--
--   $$P_G\bigl\{z(G,D)\ge(1-\epsilon)n\bigr\}>1-c_n(\epsilon),\qquad c_n(\epsilon)=3n\exp\bigl(-\delta n\epsilon\log(1/\epsilon)/8\bigr).$$
--
--   This is Proposition 3.5 of the paper, stated for supports of size at least $np$ rather than exactly $np$. The paper assumes $np$ is an integer and handles the general case through footnote 3, which needs supports of size $\lceil np\rceil$; this version covers both. It is the Bernoulli-demand ingredient of Theorem 3.4.
--
--   **Formalization Note** $z(G,D)$ is `fulfilled σ.Adj (bernoulliDemand p V)`, and the probability is `bcmProb` over the $(nd)!$ half-edge bijections. Neither $\delta$ nor $d$ is bounded above.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Proposition 3.5, p. 11, with footnote 3 (p. 11) for non-integer np

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Definitions.hex_a7.hex_e4.Def_RandRegSparse_BipartiteConfig

namespace RandRegSparse

theorem proposition_3_5_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ δ : ℝ, c₁ * Real.log (Real.log (1 / ε)) / Real.log (1 / ε) ≤ δ →
      ∀ n : ℕ, 1 ≤ n → ∀ V : Finset (Fin n), (n : ℝ) * p ≤ V.card →
      ∀ d : ℕ, (1 + δ) * Real.log (1 / ε) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        1 - 3 * n * Real.exp (-(δ * n * ε * Real.log (1 / ε)) / 8) <
          bcmProb (fun σ : BiConfig n d =>
            (1 - ε) * n ≤ fulfilled σ.Adj (bernoulliDemand p V)) := by sorry

end RandRegSparse
