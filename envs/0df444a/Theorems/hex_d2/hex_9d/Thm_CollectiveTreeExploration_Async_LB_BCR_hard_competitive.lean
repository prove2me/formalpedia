-- Prove2me | Theorems.hex_d2.hex_9d.Thm_CollectiveTreeExploration_Async_LB_BCR_hard_competitive
-- name    : CollectiveTreeExploration.Async.LB.BCR.hard_competitive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:36:03.121825+00:00
-- url     : https://prove2.me/theorems/d29d6743-a7c2-48d3-b2d9-b7e43e4b2b9f
-- title:
--   A hard family lower-bounds every competitive ratio
-- statement:
--   Let $w$ be a width, $D\ge1$, and let $G$ be a hard family with $\mathrm{Hard}(w,C,D,G)$. Let $z$ be a deterministic fractional traversal algorithm that outputs a probability distribution on the current layer of every well-formed instance of width at most $w$. If $z$ is $C_z$-competitive for width $w$, i.e. $\mathrm{Cost}(z)\le C_z\,D(h)$ on every such instance $h$ of depth $D(h)$, then
--   $$C\le C_z.$$
--
--   This is the averaging (Yao) step. A feasible algorithm keeps its mass equal to $1$, so the escape price plays no role. The expected cost on $G(1)$ is then at least $C D$, while every realization of $G(1)$ has depth exactly $D$.
--
--   **Formalization Note** The objects (random instances $\mathrm{Adv}$, expected cost $E$, escape-price cost $\mathrm{scost}$, sub-feasibility, $\mathrm{Hard}$, `gen1`, `genSucc`, `Gf`, `mOf`, `eOf`, `Dnext`, `Cnext`, $\gamma$) are defined in `Def_CollectiveTreeExploration_Async_LB_BCR`; instances, layers, transport costs and depths are those of `Def_CollectiveTreeExploration_Async_LB_Traversal`.
-- source:
--   Bubeck–Coester–Rabani, 'The Randomized k-Server Conjecture Is False!' (STOC 2023, arXiv:2211.05753), §3 and §2 (Yao's minimax, Theorem 3, p. 5).

import Mathlib
import Definitions.hex_08.hex_c1.Def_CollectiveTreeExploration_Async_LB_BCR

namespace CollectiveTreeExploration.Async.LB.BCR

open scoped BigOperators

/-- S5: a hard family bounds the competitive ratio. -/
theorem hard_competitive (w : ℕ) (C : ℝ) (D : ℕ) (G : ℕ → Adv (List ℕ)) (hG : Hard w C D G)
    (hD : 1 ≤ D) (z : FracAlg) (hz : FeasibleW w z) (Cc : ℝ) (hc : Competitive w Cc z) :
    C ≤ Cc := by sorry

end CollectiveTreeExploration.Async.LB.BCR
