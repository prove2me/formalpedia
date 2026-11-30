-- Prove2me | Theorems.hex_4c.hex_69.Thm_dusart_theta_mesh_generic_group346
-- name    : dusart_theta_mesh_generic_group346
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:51:55.302917+00:00
-- url     : https://prove2.me/theorems/4c69dc3c-2261-4bdf-bd3d-56638bb66d4f
-- title:
--   Verified numerical interval from 4193640704 to 4210417920
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(4193640704, 4210417920; 4193556514416307, 4210349551583667).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group346 : DusartNumeric.GenericSpec 4193640704 4210417920 4193556514416307 4210349551583667 := by sorry
