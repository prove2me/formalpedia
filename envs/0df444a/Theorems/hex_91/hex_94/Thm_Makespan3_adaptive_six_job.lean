-- Prove2me | Theorems.hex_91.hex_94.Thm_Makespan3_adaptive_six_job
-- name    : Makespan3.adaptive_six_job
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T15:52:28.419079+00:00
-- url     : https://prove2.me/theorems/9194de17-0a59-5179-8052-6c1c43afe973
-- title:
--   Adaptive locking: six-job iteration bound
-- statement:
--   Put $a=49/250$, $b=1/(2-a)=250/451$, $x=b^2=62500/203401$. Suppose all fractions of dispatches $i,i+1,i+2$ lie in $[a,m]$ with $m\le 1/4$. Prepend $i$ tiny jobs, then release two jobs of size $x$, then $b$ and $1-b$ at $\varepsilon$, then two jobs of size $1-x$ (actual size $P$) at $D+\varepsilon$ with $D=\max(x,m(1+x))$. All machines stay busy until $2x$ (since $ax+b=2x$), and the last two starts are separated by $\beta_{i+4}(P)(1-x)$; offline queues $(x,1-x),(x,1-x),(b,1-b)$ finish by $1+D-x+\varepsilon$. Hence
--   $$1+x+\beta_{i+4}(P)(1-x)\le\rho\,(1+\max(0,m(1+x)-x)).$$

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem adaptive_six_job (β : ℕ → ℝ → ℝ) (hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1)
    (ρ : ℝ) (hS : StrictBound (adaptive β) ρ) (m : ℝ) (hm : m ≤ 1/4) (i : ℕ)
    (hb : ∀ j p, i ≤ j → j ≤ i + 2 → 0 < p → 49/250 ≤ β j p ∧ β j p ≤ m)
    (P : ℝ) (hP : 0 < P) :
    1 + 62500/203401 + β (i + 4) P * (1 - 62500/203401) ≤
      ρ * (1 + max 0 (m * (1 + 62500/203401) - 62500/203401)) := by sorry

end Makespan3
