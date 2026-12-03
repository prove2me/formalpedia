-- Prove2me | Theorems.hex_ce.hex_7d.Thm_CityCoin_naor_hiding
-- name    : CityCoin.naor_hiding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T02:14:18.071173+00:00
-- url     : https://prove2.me/theorems/ce7d27cb-8ac6-569c-8cde-883e67e2d5e4
-- title:
--   Naor's commitment is computationally hiding
-- statement:
--   For every generator $G$ and every receiver $A$: $\mathrm{advHide}(A)\le\mathrm{advPRG}(G,\mathrm{naorRed}(A,0))+\mathrm{advPRG}(G,\mathrm{naorRed}(A,1))$, with the two fixed black-box reductions from the definition file.
-- source:
--   Naor, Bit Commitment Using Pseudorandomness, J. Cryptology 4(2), 1991, https://doi.org/10.1007/BF00196774, hiding claim

import Mathlib
import Definitions.hex_0f.hex_cd.Def_CityCoin

namespace CityCoin

/-- **Naor's commitment is computationally hiding.** For any generator `G` and any
(malicious) receiver `A`, the hiding advantage of `A` is at most the sum of the PRG
advantages of the two fixed reductions `naorRed G A false` and `naorRed G A true`. -/
theorem naor_hiding {S V : Type} [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    [AddCommGroup V] (G : S → V) (A : Receiver (naor G)) :
    advHide (naor G) A ≤ advPRG G (naorRed G A false) + advPRG G (naorRed G A true) := by
  sorry

end CityCoin
