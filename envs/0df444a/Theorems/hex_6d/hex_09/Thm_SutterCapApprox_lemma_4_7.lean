-- Prove2me | Theorems.hex_6d.hex_09.Thm_SutterCapApprox_lemma_4_7
-- name    : SutterCapApprox.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:30.874969+00:00
-- url     : https://prove2.me/theorems/6d09961d-cabd-5250-aa62-90540e3b3f14
-- title:
--   Lemma 4.7: $1-(1-\eta)^n\le n\eta$
-- statement:
--   Let $\eta\in[0,1]$ and $n\in\mathbb N$. Then $1-(1-\eta)^n\le n\eta$.
--
--   Differences from the source: none.
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 4.7, p. 19

import Mathlib

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma 4.7, arXiv:1407.8202v1, p. 19. Let `η ∈ [0, 1]` and `n ∈ ℕ`. Then
`1 − (1 − η)^n ≤ n η`. -/
theorem lemma_4_7 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (n : ℕ) :
    1 - (1 - η) ^ n ≤ (n : ℝ) * η := by sorry

end SutterCapApprox
