-- Prove2me | Theorems.hex_7b.hex_80.Thm_dusart_theta_mesh_generic_group018
-- name    : dusart_theta_mesh_generic_group018
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:10:46.114308+00:00
-- url     : https://prove2.me/theorems/7b80e006-c641-41e3-bb19-ed0baad0068f
-- title:
--   Verified numerical interval from 137748736 to 139845888
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(137748736, 139845888; 137738387741039, 139834158377204).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group018 : DusartNumeric.GenericSpec 137748736 139845888 137738387741039 139834158377204 := by sorry
