-- Prove2me | Theorems.hex_91.hex_94.Thm_dusart_theta_mesh_generic_group352
-- name    : dusart_theta_mesh_generic_group352
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:53:21.389341+00:00
-- url     : https://prove2.me/theorems/91946bd6-1f95-406d-b273-9f13593b7a5f
-- title:
--   Verified numerical interval from 4294304000 to 4311081216
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(4294304000, 4311081216; 4294236237232646, 4311003407231951).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group352 : DusartNumeric.GenericSpec 4294304000 4311081216 4294236237232646 4311003407231951 := by sorry
