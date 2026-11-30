-- Prove2me | Theorems.hex_a5.hex_f0.Thm_Makespan3_six_job_lower
-- name    : Makespan3.six_job_lower
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:34:12.118903+00:00
-- url     : https://prove2.me/theorems/a5f08d4a-1003-40a6-b7ca-645dfb5cde25
-- title:
--   Six-job lower bound $1+A+\frac{1-A}{(2-A)^2}$ for the history guard
-- statement:
--   For $\frac{19}{100}\le A\le\frac{9}{40}$ and any short rate $L$ with $0<L\le A$, the two-rate rule with the history guard cannot beat
--   $$U_6(A)=1+A+\frac{1-A}{(2-A)^2}.$$
--   That is, for every $\rho<U_6(A)$ there is a valid instance with a feasible offline deadline $T$, on which the rule has a complete run and every complete run finishes some job after $\rho T$.
--
--   With $b=\frac1{2-A}$, $x=b^2$, $y=1-b$ and small $\varepsilon>0$, the witness releases two jobs of size $x$ at $0$, jobs of sizes $b$ and $y$ at $\varepsilon$, and two jobs of size $Z=1-x-\varepsilon$ at $x+\varepsilon$; the offline queues $(x,Z),(x,Z),(b,y)$ meet $T=1+\varepsilon$. Every lock in the run is long, whatever $L$ is, and the last job finishes at $2x+(1+A)Z$. This is the six-job half of the milestone *Four- and six-job lower bounds*.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem six_job_lower (A L : ℝ) (h : Admissible A L) (h1 : 19/100 ≤ A) (h2 : A ≤ 9/40) :
    ForcedLower (twoRate .history A L) (1 + A + (1-A)/(2-A)^2) := by sorry

end Makespan3
