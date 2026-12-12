-- Prove2me | Theorems.hex_b6.hex_81.Thm_MindUploadOpen_RankRecall_known_rank_capacity_theorem
-- name    : MindUploadOpen.RankRecall.known_rank_capacity_theorem
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:26:29.541971+00:00
-- url     : https://prove2.me/theorems/b681846a-db00-54d6-914a-f2d1e3d666ab
-- title:
--   Theorem 1 — Achievability and the decoupled model's capacity upper bound
-- statement:
--   Assume $1\le p$ and $1\le m\le d$ in each term. Let $0<\kappa\le1$ and $\alpha>0$, and consider arbitrary sequences with $d,p,m\to\infty$, $m/d\to\kappa$, and $p\log p/d^2\to\alpha$. If $\alpha$ is smaller than the capacity function, the feasibility probabilities of both the coupled and decoupled models tend to $1$; if it is larger, the decoupled model's probability tends to $0$. This is the known result, Theorem 1 of the original paper.
-- source:
--   Giorlandino et al., Factual recall in linear associative memories: sharp asymptotics and mechanistic insights, arXiv:2605.10795v2 (4 Nov 2026), Section 2 equations (1)-(3), Conjecture 1; Section 5.3 equation (9), Theorem 1 and Remark 1; Section 6. https://arxiv.org/html/2605.10795v2 Theorem 1 in Section 5.3 and Appendix D. Known result, not the open goal.

import Definitions.hex_1b.hex_80.Def_MOP_RankRecall

namespace MindUploadOpen.RankRecall
open Filter
theorem known_rank_capacity_theorem (κ α : ℝ) (d p m : ℕ → ℕ)
    (hκpos : 0 < κ) (hκone : κ ≤ 1) (hsize : ∀ k : ℕ, 1 ≤ p k ∧ 1 ≤ m k ∧ m k ≤ d k)
    (hαpos : 0 < α)
    (hd : Tendsto d atTop atTop) (hp : Tendsto p atTop atTop)
    (hm : Tendsto m atTop atTop)
    (hrank : Tendsto (fun k => (m k : ℝ) / (d k : ℝ)) atTop (nhds κ))
    (hload : Tendsto (fun k => loadRatio (p k) (d k)) atTop (nhds α)) :
    ((α < criticalCapacity κ) →
      Tendsto (fun k => coupledProbability (p k) (d k) (m k)) atTop (nhds 1) ∧
      Tendsto (fun k => decoupledProbability (p k) (d k) (m k)) atTop (nhds 1)) ∧
    ((criticalCapacity κ < α) →
      Tendsto (fun k => decoupledProbability (p k) (d k) (m k)) atTop (nhds 0)) := by sorry
end MindUploadOpen.RankRecall
