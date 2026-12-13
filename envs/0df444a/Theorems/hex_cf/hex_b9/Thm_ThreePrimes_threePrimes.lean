-- Prove2me | Theorems.hex_cf.hex_b9.Thm_ThreePrimes_threePrimes
-- name    : ThreePrimes.threePrimes
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:48.471239+00:00
-- url     : https://prove2.me/theorems/cfb9e4ba-fbd8-5dc7-af3a-5f790ed1ddcb
-- title:
--   Vinogradov's three-primes theorem
-- statement:
--   There is $N_0$ such that every odd integer $N \ge N_0$ is a sum of three primes:
--   $$N = p + q + r, \qquad p, q, r \text{ prime}.$$
--
--   _Reference:_ Vinogradov (1937). The proof is the Hardy–Littlewood circle method: on the major arcs it uses the prime number theorem with error term and the Siegel–Walfisz theorem, on the minor arcs Vinogradov's estimate via Vaughan's identity, and the singular series is bounded below for odd $N$. Unconditional, with no explicit $N_0$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Main.lean#L19-L22

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction
import Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT

open ThreePrimes

theorem ThreePrimes.threePrimes : ThreePrimesStatement := by sorry
