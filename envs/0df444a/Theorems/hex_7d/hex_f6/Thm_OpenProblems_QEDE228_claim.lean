-- Prove2me | Theorems.hex_7d.hex_f6.Thm_OpenProblems_QEDE228_claim
-- name    : OpenProblems.QEDE228.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:05:26.099644+00:00
-- url     : https://prove2.me/theorems/7df6b9dc-5e89-4363-ad9b-2e3ab0b71a79
-- title:
--   Consecutive primes alternating between 1 and 3 mod 4
-- statement:
--   Let $p_n$ be the $n$-th prime. Prove that for every $k\ge3$ there are infinitely many $n$ with $p_{n+i}\equiv 2-(-1)^{i}\pmod 4$ for $0\le i<k$ (i.e. the residues run $1,3,1,3,\dots$). The first open case is $k=3$: infinitely many $n$ with $(p_n,p_{n+1},p_{n+2})\equiv(1,3,1)\pmod 4$.
-- source:
--   QED open problem QED-E228, https://floration.github.io/QED/#QED-E228

import Mathlib
import Definitions.hex_61.hex_62.Def_QED_E228

namespace OpenProblems.QEDE228
theorem claim : Claim := by sorry
end OpenProblems.QEDE228
