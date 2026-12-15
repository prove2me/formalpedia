-- Prove2me | Theorems.hex_8d.hex_e9.Thm_Helfgott_V12Endpoint_endpoint_finish
-- name    : Helfgott.V12Endpoint.endpoint_finish
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:19:52.973868+00:00
-- url     : https://prove2.me/theorems/8de93e2d-aa16-5304-ba21-2eb9a6817756
-- title:
--   V12 endpoint assembly for the case-(a1) bound
-- statement:
--   Let $0<a\le L$ and let $sa$ be a positive rational lower bound for $\sqrt a$, certified by $sa^2\le a$. If upper bounds $m$ and $s$ for the principal and secondary V12 terms satisfy
--
--   $$
--   m+s\le1.413\,a\,sa,
--   $$
--
--   then their sum is at most $1.413\,L\sqrt L$ throughout the interval.
--
--   This final comparison assembles separate main-term and secondary-term certificates into the required case-(a1) bound.
-- source:
--   https://github.com/calr3/ternary-goldbach; reusable endpoint component for a direct finite-subdivision proof of the existing V12 case-(a1) intervals.

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12

open Real
open TernaryGoldbach.MinorArcs

set_option maxHeartbeats 4000000

namespace Helfgott.V12Endpoint

theorem endpoint_finish {L a sa m s : ℝ}
    (ha₀ : 0 < a) (haL : a ≤ L) (hsa₀ : 0 < sa) (hsa : sa ^ 2 ≤ a)
    (hms : m + s ≤ 1.413 * (a * sa))
    (hm : √(12 * a1F0 L * a1X0 L * a1B0 L) ≤ m)
    (hs : a1SEC L ≤ s) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott.V12Endpoint
