-- Prove2me | Theorems.hex_c9.hex_36.Thm_Makespan3_sleepy_six
-- name    : Makespan3.sleepy_six
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:10:06.226407+00:00
-- url     : https://prove2.me/theorems/c9368e16-d5d2-528e-abb3-6e564b6b0954
-- title:
--   SLEEPY six-job lower bound
-- statement:
--   For $\frac{49}{250}\le\alpha\le\frac{47}{200}$ and $x=\frac{62500}{203401}$, static SLEEPY with fraction $\alpha$ has forced ratio at least $1+x+\alpha(1-x)$. This is the six-job gadget with constant fraction.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem sleepy_six (α : ℝ) (h0 : 49/250 ≤ α) (h1 : α ≤ 47/200) :
    ForcedLower (sleepy α) (1 + 62500/203401 + α * (1 - 62500/203401)) := by sorry

end Makespan3
