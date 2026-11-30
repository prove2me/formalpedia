-- Prove2me | Theorems.hex_af.hex_b4.Thm_dusart_theta_mesh_generic_group038
-- name    : dusart_theta_mesh_generic_group038
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T01:12:01.66083+00:00
-- url     : https://prove2.me/theorems/afb414cb-a906-4359-9de0-4998479c7ab1
-- title:
--   Verified numerical interval from 179691776 to 181788928
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(179691776, 181788928; 179687089529114, 181780756083663).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group038 : DusartNumeric.GenericSpec 179691776 181788928 179687089529114 181780756083663 := by sorry
