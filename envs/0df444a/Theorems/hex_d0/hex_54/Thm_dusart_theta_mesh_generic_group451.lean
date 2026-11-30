-- Prove2me | Theorems.hex_d0.hex_54.Thm_dusart_theta_mesh_generic_group451
-- name    : dusart_theta_mesh_generic_group451
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:07:09.396233+00:00
-- url     : https://prove2.me/theorems/d0546a3b-a3a2-4bb7-97ec-b024496d4d33
-- title:
--   Verified numerical interval from 5955248384 to 5972025600
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(5955248384, 5972025600; 5955164138686701, 5971946052504644).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group451 : DusartNumeric.GenericSpec 5955248384 5972025600 5955164138686701 5971946052504644 := by sorry
