-- Prove2me | Theorems.hex_80.hex_93.Thm_Makespan3_sleepy_optimal
-- name    : Makespan3.sleepy_optimal
-- status  : Open
-- author  : @axhoover
-- created : 2026-11-28T00:19:12.277521+00:00
-- url     : https://prove2.me/theorems/8093636f-2a1d-420a-bfb8-ede5e8551d61
-- title:
--   Optimal static locking fraction
-- statement:
--   Let $w$ be the real root of $2w^3-w^2+2w-2=0$ and $H_*=1+\frac{w}{1+w}=1.44560\ldots$, the real root of $7H^3-32H^2+51H-28$. SLEEPY with fraction $\alpha\in[0,1]$ has ratio at least $H_*$, with equality exactly at $\alpha_*=1-w=0.19624\ldots$

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem sleepy_optimal : Makespan3.SleepyOptimal := by sorry

end Makespan3
