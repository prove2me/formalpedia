-- Prove2me | Theorems.hex_67.hex_3a.Thm_ThreePrimes_K3_ge
-- name    : ThreePrimes.K3_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:59.241097+00:00
-- url     : https://prove2.me/theorems/673a5411-823a-50ee-be53-123ccbb48e78
-- title:
--   A lower bound for compositions into three parts
-- statement:
--   For every $N$, $\lfloor N/3 \rfloor^2 \le K_3(N)$, where $K_3(N) = \#\{(a, b, c) \in [1, N]^3 : a + b + c = N\}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleShift.lean#L140-L167

import Mathlib
import Definitions.hex_68.hex_6b.Def_TP_ThreePrimes_CircleShift

open Finset ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.K3_ge (N : ℕ) : ((N / 3 : ℕ) : ℝ) ^ 2 ≤ K3 N := by sorry
