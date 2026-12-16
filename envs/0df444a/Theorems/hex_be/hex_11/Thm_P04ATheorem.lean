-- Prove2me | Theorems.hex_be.hex_11.Thm_P04ATheorem
-- name    : P04ATheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:01:09.474338+00:00
-- url     : https://prove2.me/theorems/be11d427-bc03-51dc-bb8b-2b435770f758
-- title:
--   Sharp exponent for the point load of fixed interval dictionaries
-- statement:
--   If every nonempty subinterval of n consecutive points is the exact union of at most k fixed interval keys, and at most D keys cover any point, then $n^2\le4(3D)^k$. Conversely, for each $k,m\ge1$, up to $m^k$ points can be served by k keys with load at most $16km^2$. Thus the minimum worst-point load is of order $n^{2/k}$ for each fixed k. Overlap is allowed.
-- source:
--   P04, 6 December 2026, interval keys, 04:18 and 04:28 UTC.

import Definitions.hex_af.hex_36.Def_P04AResult

theorem P04ATheorem : IntervalKeys.Bounds := by sorry
