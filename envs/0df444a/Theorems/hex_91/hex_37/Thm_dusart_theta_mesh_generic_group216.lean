-- Prove2me | Theorems.hex_91.hex_37.Thm_dusart_theta_mesh_generic_group216
-- name    : dusart_theta_mesh_generic_group216
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:37:52.57798+00:00
-- url     : https://prove2.me/theorems/913730ec-b742-471c-8b82-0d16822cfea2
-- title:
--   Verified numerical interval from 2012602624 to 2029379840
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(2012602624, 2029379840; 2012559844707170, 2029339248153841).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group216 : DusartNumeric.GenericSpec 2012602624 2029379840 2012559844707170 2029339248153841 := by sorry
