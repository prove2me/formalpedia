-- Prove2me | Theorems.hex_7a.hex_31.Thm_BOLDSelect_Balance_rateI_toReal_le_of_mean_le_of_le
-- name    : BOLDSelect.Balance.rateI_toReal_le_of_mean_le_of_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:46:59.116033+00:00
-- url     : https://prove2.me/theorems/7a314b2f-c5c9-50ec-bf2b-19fbd36e9f83
-- title:
--   The rate function is nondecreasing to the right of the mean
-- statement:
--   Let $F_z(p)$ be a probability law on $\mathbb R$ with finite mean $p$, and let $I_z(\cdot\,;p)$ be its Cramér rate function. Suppose $p\le w\le u$ and that $(v,p)$ lies in the effective domain of $I_z$ for every $v\in[p,u]$. Then
--
--   $$I_z(w;p)\le I_z(u;p).$$
--
--   That is, the rate function is nondecreasing to the right of the mean. This is the mirror image of the left-hand monotonicity statement, and it follows in the same way from convexity and $I_z(p;p)=0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3371 (properties of the rate function $I_x(\cdot;\theta)$); used in §4 p. 3374 (proof of Theorem 1)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- `u ↦ I_z(u;p)` is nondecreasing on `[p, ∞)` (as long as it is finite there). -/
theorem rateI_toReal_le_of_mean_le_of_le {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (z : Fin M)
    (p u w : ℝ) (hP : IsProbabilityMeasure (Fam z p)) (hint : Integrable id (Fam z p))
    (hmean : ∫ t, t ∂(Fam z p) = p) (hpw : p ≤ w) (hwu : w ≤ u)
    (hdom : ∀ v ∈ Icc p u, (v, p) ∈ effDom Fam z) :
    (rateI Fam z w p).toReal ≤ (rateI Fam z u p).toReal := by sorry

end BOLDSelect.Balance
