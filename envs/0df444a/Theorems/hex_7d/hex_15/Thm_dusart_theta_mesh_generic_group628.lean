-- Prove2me | Theorems.hex_7d.hex_15.Thm_dusart_theta_mesh_generic_group628
-- name    : dusart_theta_mesh_generic_group628
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-10-17T02:27:23.813467+00:00
-- url     : https://prove2.me/theorems/7d156ff1-c2c0-4754-8074-beb3153f80a0
-- title:
--   Verified numerical interval from 8924815616 to 8941592832
-- statement:
--   Let $S(a,b;u,v)$ be a predicate on four natural numbers that validates every elementary block accepted by the finite checker under its validity and size conditions, and is closed under concatenating adjacent intervals with matching carries. Then
--
--   $$S(8924815616, 8941592832; 8924714659064325, 8941493543437037).$$
--
--   The last two arguments are endpoint carries with scale one million. This result provides a verified numerical interval for composing the finite Chebyshev theta estimate.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Supporting finite-certificate formalization for TaoFivePrimes.dusart_theta_log_four_finite_mesh_certificate.

import Definitions.hex_79.hex_74.Def_dusart_theta_mesh_numeric

theorem dusart_theta_mesh_generic_group628 : DusartNumeric.GenericSpec 8924815616 8941592832 8924714659064325 8941493543437037 := by sorry
