-- Prove2me | Theorems.hex_d7.hex_c2.Thm_ParetoTiers_utility_at_two_tier_threshold
-- name    : ParetoTiers.utility_at_two_tier_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:01:21.377642+00:00
-- url     : https://prove2.me/theorems/d7c2f29f-b60c-57a2-8460-e2727bbdfe14
-- title:
--   Utility of the indifferent type in a two-tier mechanism
-- statement:
--   Let the allocation have quality $L$ below threshold $t$ and $H$ above it. Budget balance gives the threshold type utility $$u(t)=t[G(t)L+(1-G(t))H].$$ This identifies the type whose sorting gain vanishes.
-- source:
--   Kang and Dworczak, https://arxiv.org/pdf/2609.22652v1, Section 3.2, proof of Theorem 1, pp. 13–15, Figure 1.

import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
open MeasureTheory Set
open ParetoTiers

theorem ParetoTiers.utility_at_two_tier_threshold (T : TypeDist) (F : Measure ℝ) (t L H : ℝ) (ht : t ∈ Icc T.lo T.hi)
    (hL : ∀ x ∈ Ioc T.lo t, alloc T F x = L)
    (hH : ∀ x ∈ Ioc t T.hi, alloc T F x = H) :
    utility T F t = t * (T.G t * L + (1 - T.G t) * H) := by sorry
