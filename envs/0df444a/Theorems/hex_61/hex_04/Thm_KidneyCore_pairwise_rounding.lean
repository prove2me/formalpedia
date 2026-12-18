-- Prove2me | Theorems.hex_61.hex_04.Thm_KidneyCore_pairwise_rounding
-- name    : KidneyCore.pairwise_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:11:57.325479+00:00
-- url     : https://prove2.me/theorems/61043a76-26ed-5fb0-bd38-49e57aea1c14
-- title:
--   Pairwise rounding loses at most $\nu(G)$ units of organizational utility
-- statement:
--   Consider a finite partition exchange economy with pairwise exchange ($\Delta=2$), so that feasible exchanges are matchings of the mutual-compatibility graph $G$, and let $\nu(G)$ be the maximum number of independent odd cycles of $G$ (Definition 5). Let $y$ be any fractional exchange, i.e. nonnegative weights on two-cycles with total weight at most one at every vertex, and set
--
--   $$b_i:=\Big\lfloor \sum_{e}\gamma^i_e\,y_e\Big\rfloor,\qquad \gamma^i_e=|e\cap U^i|\qquad(i\in N).$$
--
--   Then there is an integral exchange (matching) $E$ of $G$ whose aggregate positive deficit satisfies
--
--   $$\sum_{i\in N}\big(b_i-u_i(E)\big)^+\ \le\ \nu(G).$$
--
--   This is the rounding step in the proof of Theorem 2: after an extreme-point argument the fractional part reduces to a family of odd cycles, which can be taken independent, and rounding loses at most one vertex per cycle. Combined with the Rounding Lemma (Lemma 2) and one donor per unit of deficit it yields the $\nu(G)$-supplemented core.
--
--   **Formalization Note** $b_i$ is `y.utilityFloor E i`, the deficit is `aggregateDeficit`, and the pairwise setting is `E.graph.cycleBound = 2`.
-- source:
--   Gergely Csáji and Thành Nguyen, Core-Stable Kidney Exchange via Altruistic Donors, arXiv:2602.10725v2, proof of Theorem 2, pp. 13–14 ("From this, it follows that we can round z* to a matching E that satisfies that at most ν(G) vertices are unmatched from these cycles").

import Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
import Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber

namespace KidneyCore

theorem pairwise_rounding {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hpairwise : E.graph.cycleBound = 2)
    (y : FractionalExchange E.graph) (hy : y.IsFeasible) (ν : ℕ)
    (hν : IsIndependentOddCycleNumber E.graph ν) :
    ∃ X : Exchange E.graph, aggregateDeficit E (y.utilityFloor E) X ≤ ν := by sorry

end KidneyCore
