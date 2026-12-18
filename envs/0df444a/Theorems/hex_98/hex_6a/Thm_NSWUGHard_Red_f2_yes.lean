-- Prove2me | Theorems.hex_98.hex_6a.Thm_NSWUGHard_Red_f2_yes
-- name    : NSWUGHard.Red.f2_yes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:01:40.429032+00:00
-- url     : https://prove2.me/theorems/986afadf-9802-5957-8c77-544cd746586a
-- title:
--   YES case of Theorem 4.1 for the concrete reduction instance
-- statement:
--   Let $\varepsilon\in(0,1)$ and $0\le\delta\le\varepsilon$ be rationals and $L$ a bi-regular unique games instance with $R\ge1$ labels and at least one edge in the YES case of Conjecture 2.1 for $\delta$. Then the concrete reduction instance `cF2` is a Problem Instance Family 2 instance with an allocation giving $2n/3$ agents a large good valued $1/\varepsilon$ and every other agent utility at least $\frac3n(1-\varepsilon)$.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 4.1 and its proof (YES Case), pp. 13–17

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Red

/-- YES case of Theorem 4.1 for the concrete reduction instance. -/
theorem f2_yes (ε δ : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε)
    (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (hYes : L.Yes (δ : ℝ)) : fam2YesProp ε (L.cF2 ε δ) := by sorry

end NSWUGHard.Red
