-- Prove2me | Theorems.hex_70.hex_bd.Thm_AHU_Arith_theorem_8_15
-- name    : AHU.Arith.theorem_8_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:46.63858+00:00
-- url     : https://prove2.me/theorems/70bd1f03-cf1d-5999-b028-f8132de91625
-- title:
--   Theorem 8.15 — Euclid's algorithm computes GCD(a0, a1)
-- statement:
--   For positive integers $a_0,a_1$, Euclid's algorithm correctly computes $\mathrm{GCD}(a_0,a_1)$: the remainder sequence $a_0,a_1,\dots$ has a last nonzero term $a_k$ ($a_{k+1}=0$), and $a_k$ is the greatest common divisor of $a_0$ and $a_1$ (positive, divides both, divisible by every common divisor).
--
--   Differences from the source:
--   - encoding: 'Euclid's algorithm correctly computes GCD(a0, a1)' → (∃ g, EuclidOutput a₀ a₁ g) ∧ ∀ g, EuclidOutput a₀ a₁ g → IsGCD a₀ a₁ g; reason: the algorithm halts (a last nonzero remainder exists) and its output a_k is the GCD of the Definition on p. 300
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 8.15, p. 300

import Mathlib
import Definitions.hex_78.hex_51.Def_AHU_Arith_IsGCD
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq

namespace AHU.Arith

/-- Theorem 8.15 (p. 300), Aho, Hopcroft & Ullman (1974): Euclid's algorithm correctly computes
`GCD(a₀, a₁)` for positive integers `a₀, a₁`: the remainder sequence has a last nonzero term
`a_k` (`a_{k+1} = 0`), and every such output is the greatest common divisor of `a₀` and `a₁`. -/
theorem theorem_8_15 (a₀ a₁ : ℤ) (h₀ : 0 < a₀) (h₁ : 0 < a₁) :
    (∃ g : ℤ, EuclidOutput a₀ a₁ g) ∧ ∀ g : ℤ, EuclidOutput a₀ a₁ g → IsGCD a₀ a₁ g := by sorry

end AHU.Arith
