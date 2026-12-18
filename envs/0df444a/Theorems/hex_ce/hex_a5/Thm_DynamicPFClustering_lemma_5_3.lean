-- Prove2me | Theorems.hex_ce.hex_a5.Thm_DynamicPFClustering_lemma_5_3
-- name    : DynamicPFClustering.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:46.723471+00:00
-- url     : https://prove2.me/theorems/cea5d554-d760-546f-8347-c8f74e07b56c
-- title:
--   Lemma 5.3 — GreedyCapture covers every eligible comparison set (corrected: bound measured from the capturing center)
-- statement:
--   If GreedyCapture run on $N$ with group size $h$ returns groups $\mathcal G$, each captured at a feasible center $\mathrm{serv}(G)$, then for every $S\subseteq N$ with $|S|\ge h$, feasible $y$, and $r=\max_{i\in S}d(i,y)$, some $G\in\mathcal G$ satisfies $d(\mathrm{serv}(G),y)\le2r$ and $r_{ball}(G)\le r$; moreover $\mathrm{serv}(G)$ is feasible and every member of $G$ is within $r_{ball}(G)$ of it, so $\mathrm{serv}(G)$ is a center of a minimum enclosing ball of $G$.
--
--   Differences from the source:
--   - correction: the printed bound $d(c_{ball}(G),y)\le 2r$ fails when $c_{ball}(G)$ is a tied minimizer other than the center that captured $G$ (counterexample in DISPROOF.md). The proof on pp. 20-21 measures from the capturing center, which attains $r_{ball}(G)$; the corrected statement bounds that center and asserts that it is a valid choice of $c_{ball}(G)$. Only the choice of minimizer is restricted; the constant 2 and both clauses are kept.
--   - encoding: the finite maximum is supplied by its upper-bound and attaining-member characterization. At $h=0$ the printed loop never terminates, so no output exists and the statement is vacuous there.
-- source:
--   arXiv:2612.10239v1, Lemma 5.3, p. 20 (PDF 20)

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

namespace DynamicPFClustering

/-- Lemma 5.3, arXiv:2612.10239v1, p. 20, corrected.  The center of a returned group is the
center `serve G` at which GreedyCapture captured it; the conclusion also records that this
center attains `r_ball(G)`, so it is a valid choice of `c_ball(G)`.  For an arbitrary tied
minimizer `c_ball(G)` the printed bound fails (see DISPROOF.md). -/
theorem lemma_5_3 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (groups : GroupFamily Agent) (serve : Group Agent → X)
    (hout : GreedyCapture P N h groups serve)
    (S : Group Agent) (y : X) (r : ℝ)
    (hS : S ⊆ N) (hcard : h ≤ S.card) (hy : y ∈ P.feasible)
    (hmax : (∀ i ∈ S, dist (P.location i) y ≤ r) ∧
      ∃ i ∈ S, dist (P.location i) y = r) :
    ∃ G ∈ groups,
      dist (serve G) y ≤ 2 * r ∧ P.ballRadius G ≤ r ∧
      serve G ∈ P.feasible ∧ ∀ i ∈ G, dist (P.location i) (serve G) ≤ P.ballRadius G := by sorry

end DynamicPFClustering
