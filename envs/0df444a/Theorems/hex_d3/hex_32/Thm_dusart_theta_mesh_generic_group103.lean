-- Prove2me | Theorems.hex_d3.hex_32.Thm_dusart_theta_mesh_generic_group103
-- name    : dusart_theta_mesh_generic_group103
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:27:44.216442+00:00
-- url     : https://prove2.me/theorems/d332c3ce-4370-4f9f-a01f-e5dcecee9186
-- title:
--   Verified numerical interval from 460710144 to 469098752
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(460710144, 469098752; 460691603070200, 469084854459180).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group103 : DusartNumeric.GenericSpec 460710144 469098752 460691603070200 469084854459180 := by sorry
