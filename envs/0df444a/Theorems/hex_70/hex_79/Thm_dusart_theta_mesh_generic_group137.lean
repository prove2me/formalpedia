-- Prove2me | Theorems.hex_70.hex_79.Thm_dusart_theta_mesh_generic_group137
-- name    : dusart_theta_mesh_generic_group137
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:29:08.28736+00:00
-- url     : https://prove2.me/theorems/7079153f-b646-42af-8e79-5966393e84e9
-- title:
--   Verified numerical interval from 745922816 to 754311424
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(745922816, 754311424; 745897095208335, 754274368879725).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group137 : DusartNumeric.GenericSpec 745922816 754311424 745897095208335 754274368879725 := by sorry
