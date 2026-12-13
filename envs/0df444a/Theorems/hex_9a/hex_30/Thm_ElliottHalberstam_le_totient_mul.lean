-- Prove2me | Theorems.hex_9a.hex_30.Thm_ElliottHalberstam_le_totient_mul
-- name    : ElliottHalberstam.le_totient_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:29:03.117675+00:00
-- url     : https://prove2.me/theorems/9a30a4cf-9969-58f2-a6cf-63b68ff564c1
-- title:
--   q ≤ φ(q)(log₂ q + 1)
-- statement:
--   For every natural number $q$,
--   $$q \le \varphi(q)\,\big(\lfloor \log_2 q \rfloor + 1\big),$$
--   where $\varphi$ is Euler's totient function.
--
--   _Role:_ an explicit form of $q/\varphi(q) \ll \log q$, used to bound sums of $1/\varphi(q)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DivisorBounds.lean#L118-L147

import Mathlib

open Finset

theorem ElliottHalberstam.le_totient_mul (q : ℕ) : q ≤ q.totient * (Nat.log 2 q + 1) := by sorry
