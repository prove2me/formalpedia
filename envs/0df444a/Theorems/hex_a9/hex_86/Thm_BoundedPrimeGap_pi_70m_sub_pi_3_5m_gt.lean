-- Prove2me | Theorems.hex_a9.hex_86.Thm_BoundedPrimeGap_pi_70m_sub_pi_3_5m_gt
-- name    : BoundedPrimeGap.pi_70m_sub_pi_3_5m_gt
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-14T07:23:13.315831+00:00
-- url     : https://prove2.me/theorems/a9864a6e-cb94-5f4b-b6a0-cb171964537d
-- title:
--   Primes in (3.5e6, 7e7]: pi(7e7) - pi(3.5e6) > 3.5e6
-- statement:
--   Finite numerical input: the interval $(3.5\times10^6,\,7\times10^7]$ contains more than $3\,500\,000$ primes, i.e. $\pi(7\times10^7)-\pi(3.5\times10^6) > 3\,500\,000$. This is a finite sieve computation up to $7\times10^7$; no structural difficulty is hidden. It is an Open leaf because no proved platform bound is strong enough at this range.
--
--   Matches Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), eq. (4.1).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib

namespace BoundedPrimeGap

theorem pi_70m_sub_pi_3_5m_gt :
    3500000 < Nat.primeCounting 70000000 - Nat.primeCounting 3500000 := by
  sorry

end BoundedPrimeGap
