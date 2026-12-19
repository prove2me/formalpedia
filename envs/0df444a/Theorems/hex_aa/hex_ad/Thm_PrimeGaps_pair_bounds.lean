-- Prove2me | Theorems.hex_aa.hex_ad.Thm_PrimeGaps_pair_bounds
-- name    : PrimeGaps.pair_bounds
-- status  : Proved
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:54:49.209462+00:00
-- url     : https://prove2.me/theorems/aaad95ea-3a77-5cdc-b40c-17c528155a83
-- title:
--   Lower and upper density bounds for plausible pairs
-- statement:
--   A relation $A\subseteq\mathbf Z^2$ is plausible if it is translation and interchange invariant and contains a pair of distinct elements from each admissible 50-element set. Let $\delta(2,50)$ be the infimum of the lower limit of $|A\cap[-N,N]^2|/(2N)^2$ over these relations. Then $$\frac1{294}\le\delta(2,50)\le\frac1{210}.$$
-- source:
--   https://hexagonmath.org/pdf/2612.03963v1#page=4 — Adnan Ahmad, Equation (3), proof of the improved lower bound

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
set_option autoImplicit false

theorem PrimeGaps.pair_bounds : 1 / 294 ≤ PrimeGaps.delta250 ∧ PrimeGaps.delta250 ≤ 1 / 210 := by sorry
