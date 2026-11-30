-- Prove2me | Theorems.hex_63.hex_e5.Thm_dusart_theta_mesh_generic_group196
-- name    : dusart_theta_mesh_generic_group196
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:05:14.376197+00:00
-- url     : https://prove2.me/theorems/63e5cdd3-4256-4a74-813a-d010cb3df83e
-- title:
--   Verified numerical interval from 1677058304 to 1693835520
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(1677058304, 1693835520; 1677016556515802, 1693802801753479).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group196 : DusartNumeric.GenericSpec 1677058304 1693835520 1677016556515802 1693802801753479 := by sorry
