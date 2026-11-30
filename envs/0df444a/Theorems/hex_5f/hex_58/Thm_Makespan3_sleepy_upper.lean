-- Prove2me | Theorems.hex_5f.hex_58.Thm_Makespan3_sleepy_upper
-- name    : Makespan3.sleepy_upper
-- status  : Open
-- author  : @axhoover
-- created : 2026-11-29T18:10:07.460781+00:00
-- url     : https://prove2.me/theorems/5f58518c-9dc8-41b8-86d2-d71629ff5334
-- title:
--   SLEEPY upper bound at the optimal fraction
-- statement:
--   Let $w$ be a real root of $2w^3-w^2+2w-2=0$ and $H=1+\frac{w}{1+w}$. Static SLEEPY with lock fraction $1-w$ finishes every run on every valid input by $H$ times any feasible offline deadline.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem sleepy_upper (w : ℝ) (hw : RootW w) : StrictBound (sleepy (1 - w)) (1 + w/(1+w)) := by sorry

end Makespan3
