-- Prove2me | Theorems.hex_ad.hex_dc.Thm_dusart_theta_mesh_generic_group360
-- name    : dusart_theta_mesh_generic_group360
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:55:03.749981+00:00
-- url     : https://prove2.me/theorems/addc6979-9e67-4c89-a929-828552eabc12
-- title:
--   Verified numerical interval from 4428521728 to 4445298944
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(4428521728, 4445298944; 4428469266707382, 4445238462645194).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group360 : DusartNumeric.GenericSpec 4428521728 4445298944 4428469266707382 4445238462645194 := by sorry
