-- Prove2me | Theorems.hex_d4.hex_93.Thm_dusart_theta_mesh_generic_group276
-- name    : dusart_theta_mesh_generic_group276
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:44:46.918311+00:00
-- url     : https://prove2.me/theorems/d49367ea-d34b-470d-9f53-4b0064283a76
-- title:
--   Verified numerical interval from 3019235584 to 3036012800
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(3019235584, 3036012800; 3019174174906521, 3035947132446844).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group276 : DusartNumeric.GenericSpec 3019235584 3036012800 3019174174906521 3035947132446844 := by sorry
