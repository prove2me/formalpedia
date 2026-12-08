-- Prove2me | Theorems.hex_99.hex_29.Thm_BrickworkShadows_sec4_random_pauli
-- name    : BrickworkShadows.sec4_random_pauli
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:21.915482+00:00
-- url     : https://prove2.me/theorems/99299771-528a-5cb0-a122-711a8e48d225
-- title:
--   Sec. 4 — for a uniformly random Pauli string a brick is fully supported with probability $9/16>3/8$, the half-supported probability
-- statement:
--   For a uniformly random Pauli string $v\in\mathbb F_2^{2n}$ ($n=2M$), the probability that the $i$-th brick of the second layer is fully supported is $9/16$ and the probability that it is half supported is $3/8$; in particular the former is strictly larger.
--
--   Differences from the source:
--   - generalization: "the probability of the ith brick to be fully supported is strictly larger than the probability of being half supported" → the exact probabilities 9/16 and 3/8 (as counts over all 4^n labels divided by 4^n) and the strict inequality of the counts; reason: the exact values imply the printed comparison, which is also stated
--   - reading: "random Pauli string" → the uniform distribution on F₂^{2n}, stated as counts; reason: the only distribution named in the context
-- source:
--   arXiv:2211.09835v2, Sec. 4, p. 12

import Mathlib
import Definitions.hex_b4.hex_19.Def_BrickworkShadows_SupportedBricks

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Sec. 4, p. 12: for a uniformly random Pauli string `v ∈ F₂^{2n}` (`n = 2M`),
the probability that the `i`-th brick is fully supported (`9/16`) is strictly larger than the
probability that it is half supported (`3/8`); stated as exact counts over all `4^n` labels. -/
theorem sec4_random_pauli (M : ℕ) [NeZero M] (j : Fin M) :
    ((Finset.univ.filter fun v : PauliLabel (2 * M) => fullySupported M v j).card : ℚ) /
        4 ^ (2 * M) = 9 / 16 ∧
    ((Finset.univ.filter fun v : PauliLabel (2 * M) => halfSupported M v j).card : ℚ) /
        4 ^ (2 * M) = 3 / 8 ∧
    (Finset.univ.filter fun v : PauliLabel (2 * M) => halfSupported M v j).card <
      (Finset.univ.filter fun v : PauliLabel (2 * M) => fullySupported M v j).card := by sorry

end BrickworkShadows
