-- Prove2me | Theorems.hex_8a.hex_31.Thm_dusart_theta_mesh_generic_group461
-- name    : dusart_theta_mesh_generic_group461
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:05:24.157472+00:00
-- url     : https://prove2.me/theorems/8a31f741-86bb-44ac-9984-ce6d537b3bb7
-- title:
--   Verified numerical interval from 6123020544 to 6139797760
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(6123020544, 6139797760; 6122943390771179, 6139742675747111).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group461 : DusartNumeric.GenericSpec 6123020544 6139797760 6122943390771179 6139742675747111 := by sorry
