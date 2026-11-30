-- Prove2me | Theorems.hex_9d.hex_e2.Thm_Makespan3_adaptive_two_job
-- name    : Makespan3.adaptive_two_job
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T15:52:28.241418+00:00
-- url     : https://prove2.me/theorems/9de2c068-bd25-5e50-ab45-aea83a057c11
-- title:
--   Adaptive locking: two-job staggered bound at any dispatch index
-- statement:
--   Let $\beta_k(p)\in[0,1]$ be any adaptive lock fraction (dispatch number $k$, job size $p$). If the adaptive rule has strict ratio at most $\rho$, then for every dispatch index $i$ and size $P>0$, with $u=\beta_i(P)$,
--   $$1+\frac{1-u}{2-u}\le\rho.$$
--   Proof idea: prepend $i$ tiny jobs (released at $0$, total time $\to 0$) so that the next dispatch has index $i$; after they finish, release jobs of sizes $x=1/(2-u)$ and $g=1-x$ (scaled so the first has size $P$), then two jobs of size $2g-\varepsilon$ just after the second start $ux$. Offline makespan $\to 1$, online $\ge 1+g-\varepsilon$ for every machine choice.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem adaptive_two_job (β : ℕ → ℝ → ℝ) (hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1)
    (ρ : ℝ) (hS : StrictBound (adaptive β) ρ) (i : ℕ) (P : ℝ) (hP : 0 < P) :
    1 + (1 - β i P) / (2 - β i P) ≤ ρ := by sorry

end Makespan3
