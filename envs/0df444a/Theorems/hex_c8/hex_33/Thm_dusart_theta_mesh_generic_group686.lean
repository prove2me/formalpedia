-- Prove2me | Theorems.hex_c8.hex_33.Thm_dusart_theta_mesh_generic_group686
-- name    : dusart_theta_mesh_generic_group686
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:34:56.504692+00:00
-- url     : https://prove2.me/theorems/c8334f41-03c8-48d3-a3df-62a3f76c0951
-- title:
--   Verified numerical interval from 9897894144 to 9914671360
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(9897894144, 9914671360; 9897845153727891, 9914605176702541).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group686 : DusartNumeric.GenericSpec 9897894144 9914671360 9897845153727891 9914605176702541 := by sorry
