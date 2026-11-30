-- Prove2me | Theorems.hex_9b.hex_82.Thm_NullConeCornerMatchingClock_collar_length_from_rate
-- name    : NullConeCornerMatchingClock.collar_length_from_rate
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:51:26.152969+00:00
-- url     : https://prove2.me/theorems/9b82ada4-b0ad-4ba7-8c6f-3f14b3dbb435
-- title:
--   Length bound from the focusing rate on a null collar
-- statement:
--   Fix $0<d<1$. Let $\Xi:\mathbb R\to\mathbb R$ have a continuous derivative $r=\Xi'$ and be nondecreasing on $[1-d,1]$, with $r\ge0$ there. A continuous nonnegative speed $s$ on this interval satisfying $v\,s(v)^2\le4r(v)$ obeys
--   $$\left(\int_{1-d}^1s(v)\,dv\right)^2
--   \le\frac{8d}{1-d}\left[\log\!\left(\frac1d\int_{1-d}^1e^{\Xi(v)-\Xi(1-d)}\,dv\right)+2\right].$$
--   The formal statement takes the speed to be a continuous function on $\mathbb R$ and imposes its sign and rate bounds on the collar.
-- source:
--   Scalar estimate for the focusing and optical clock of Chandrasekaran (2026), https://arxiv.org/html/2611.34924v1#S3.E26

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Set
open scoped Interval

theorem NullConeCornerMatchingClock.collar_length_from_rate (Xi rate speed : ℝ → ℝ)
    (hder : ∀ v, HasDerivAt Xi (rate v) v)
    (hRate : Continuous rate) (hSpeed : Continuous speed)
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hm : MonotoneOn Xi (Icc (1 - d) 1))
    (hpos : ∀ v ∈ Icc (1 - d) 1, 0 ≤ rate v)
    (hSpeed_nonneg : ∀ v ∈ Icc (1 - d) 1, 0 ≤ speed v)
    (hRate_bound : ∀ v ∈ Icc (1 - d) 1, v * speed v ^ 2 ≤ 4 * rate v) :
    (∫ v in (1-d)..1, speed v) ^ 2 ≤
      8 * d / (1-d) *
        (Real.log ((∫ v in (1-d)..1, Real.exp (Xi v - Xi (1-d))) / d) + 2) := by sorry
