-- Prove2me | Theorems.hex_ac.hex_84.Thm_dusart_theta_mesh_generic_group469
-- name    : dusart_theta_mesh_generic_group469
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:05:54.74021+00:00
-- url     : https://prove2.me/theorems/ac842990-1b4f-45d6-8b3f-42532fc6ee3c
-- title:
--   Verified numerical interval from 6257238272 to 6274015488
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(6257238272, 6274015488; 6257181700861228, 6273956230527808).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group469 : DusartNumeric.GenericSpec 6257238272 6274015488 6257181700861228 6273956230527808 := by sorry
