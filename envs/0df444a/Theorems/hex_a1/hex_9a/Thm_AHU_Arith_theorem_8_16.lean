-- Prove2me | Theorems.hex_a1.hex_9a.Thm_AHU_Arith_theorem_8_16
-- name    : AHU.Arith.theorem_8_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:14.330176+00:00
-- url     : https://prove2.me/theorems/a19a783c-74a7-55d5-8224-9688f021a687
-- title:
--   Theorem 8.16 — Algorithm 8.6 computes GCD(a0, a1) and x, y with a0·x + a1·y = GCD(a0, a1)
-- statement:
--   For positive integers $a_0,a_1$, Algorithm 8.6 halts and computes $\mathrm{GCD}(a_0,a_1)$ and numbers $x$ and $y$ such that $a_0x+a_1y=\mathrm{GCD}(a_0,a_1)$.
--
--   Differences from the source:
--   - encoding: Algorithm 8.6 computes GCD(a0, a1), x and y → (∃ g x y, ExtEuclidOutput a₀ a₁ g x y) ∧ every output (g, x, y) satisfies IsGCD a₀ a₁ g ∧ a₀ x + a₁ y = g; reason: the algorithm halts and every output it writes (line 8) has both properties
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 8.16, p. 302

import Mathlib
import Definitions.hex_78.hex_51.Def_AHU_Arith_IsGCD
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_96.hex_40.Def_AHU_Arith_bezX

namespace AHU.Arith

/-- Theorem 8.16 (p. 302), Aho, Hopcroft & Ullman (1974): on positive integers `a₀, a₁`,
Algorithm 8.6 halts, and whatever it writes, `(g, x, y)`, satisfies `g = GCD(a₀, a₁)` and
`a₀ x + a₁ y = GCD(a₀, a₁)`. -/
theorem theorem_8_16 (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) :
    (∃ g x y : ℤ, ExtEuclidOutput a₀ a₁ g x y) ∧
      ∀ g x y : ℤ, ExtEuclidOutput a₀ a₁ g x y → IsGCD a₀ a₁ g ∧ a₀ * x + a₁ * y = g := by sorry

end AHU.Arith
