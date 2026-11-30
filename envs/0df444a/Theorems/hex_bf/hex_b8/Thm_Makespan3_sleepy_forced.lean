-- Prove2me | Theorems.hex_bf.hex_b8.Thm_Makespan3_sleepy_forced
-- name    : Makespan3.sleepy_forced
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:10:01.362745+00:00
-- url     : https://prove2.me/theorems/bfb8ab15-8e2b-56a0-8048-0a21048acf39
-- title:
--   SLEEPY lower bound for every fraction
-- statement:
--   Let $w$ be a real root of $2w^3-w^2+2w-2=0$ and $H=1+\frac{w}{1+w}$. For every lock fraction $\alpha\in[0,1]$ and every $\rho<H$, some input defeats $\rho$ for static SLEEPY with fraction $\alpha$ in every run.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem sleepy_forced (w : ℝ) (hw : RootW w) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ForcedLower (sleepy α) (1 + w/(1+w)) := by sorry

end Makespan3
