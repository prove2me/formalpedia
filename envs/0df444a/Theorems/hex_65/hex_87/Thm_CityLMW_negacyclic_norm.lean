-- Prove2me | Theorems.hex_65.hex_87.Thm_CityLMW_negacyclic_norm
-- name    : CityLMW.negacyclic_norm
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:38.358336+00:00
-- url     : https://prove2.me/theorems/6587b57d-bd80-5926-8590-22cf2aaa0192
-- title:
--   Norm of a product in $\mathbb Z_q[Z]/(Z^n+1)$
-- statement:
--   For $n\ge1$ and $a,b\in\mathbb Z_q[Z]/(Z^n+1)$, $\|ab\|_\infty\le n\,\|a\|_\infty\|b\|_\infty$, where $\|\cdot\|_\infty$ is the largest absolute value of a centered coefficient.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Proof of Theorem 3.2, p. 17

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Norm of a product in `ZMod q[Z]/(Z^n+1)`** (used in the proof of Theorem 3.2):
`‖a·b‖_∞ ≤ n·‖a‖_∞·‖b‖_∞`, with norms of centered coefficients. -/
theorem negacyclic_norm (n q : ℕ) [NeZero q] (hn : 0 < n) (a b : Q n q) :
    normQ (a * b) ≤ n * normQ a * normQ b := by sorry

end CityLMW
