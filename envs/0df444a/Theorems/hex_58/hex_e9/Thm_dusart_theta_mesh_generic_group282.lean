-- Prove2me | Theorems.hex_58.hex_e9.Thm_dusart_theta_mesh_generic_group282
-- name    : dusart_theta_mesh_generic_group282
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:46:24.545748+00:00
-- url     : https://prove2.me/theorems/58e995ed-9800-46f0-8623-d5a6e35f4df3
-- title:
--   Verified numerical interval from 3119898880 to 3136676096
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(3119898880, 3136676096; 3119836975067355, 3136611622718680).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group282 : DusartNumeric.GenericSpec 3119898880 3136676096 3119836975067355 3136611622718680 := by sorry
