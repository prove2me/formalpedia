-- Prove2me | Theorems.hex_ac.hex_d8.Thm_CityGG_main
-- name    : CityGG.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:21.319722+00:00
-- url     : https://prove2.me/theorems/acd82e49-cd83-5d71-b852-9287cedc2356
-- title:
--   Generic discrete logarithm needs $\Omega(\sqrt p)$ group operations
-- statement:
--   If a generic algorithm $T$ with outputs in $\mathbb Z_p$ is $(m,e)$-bounded for some $e$ and computes discrete logarithms with probability at least $1/2$, then
--   $$p\le(m+3)^2.$$
-- source:
--   V. Shoup, Lower Bounds for Discrete Logarithms and Related Problems, EUROCRYPT 1997, https://doi.org/10.1007/3-540-69053-0_18 (Theorems 1-3: generic DLOG, DH and DDH bounds); model of U. Maurer, Abstract Models of Computation in Cryptography, IMA C&C 2005, https://doi.org/10.1007/11586821_1 (Section 3). Constants are this formalization's.

import Definitions.hex_c5.hex_bc.Def_CityGG

namespace CityGG

/-- **Generic DLOG needs `√p` group operations.** A generic algorithm with at most `m` group
operations (and any number `e` of equality queries) that computes discrete logarithms in a
group of prime order `p` with probability at least `1/2` satisfies `p ≤ (m + 3)²`. -/
theorem main (p : ℕ) [Fact p.Prime] (T : GAlg (ZMod p)) (m e : ℕ) (hT : T.Bounded m e)
    (hs : 1 / 2 ≤ dlogSucc p T) : p ≤ (m + 3) ^ 2 := by sorry

end CityGG
