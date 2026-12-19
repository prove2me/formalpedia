-- Prove2me | Theorems.hex_64.hex_a9.Thm_AbcLean_Goal_abc_int
-- name    : AbcLean.Goal.abc_int
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-19T13:02:06.424696+00:00
-- url     : https://prove2.me/theorems/64a9b8d8-86c2-58f7-b19b-a4932e610678
-- title:
--   The $abc$ conjecture for integers
-- statement:
--   The **`abc` conjecture for integers** is the sign-symmetric form of the conjecture: the three terms may be negative, and all three are bounded by their largest absolute value.
--
--   Let `\varepsilon > 0` be a real number, and let `a`, `b` and `c` be nonzero integers satisfying `a + b = c` and `\gcd(a,b)=1`, in the sense that `a` and `b` have no common prime factor. Write `\operatorname{rad}(m)` for the radical of a nonzero integer `m`, the product of the distinct primes dividing `m`. Then there is a constant `K`, depending only on `\varepsilon`, such that
--
--   $$
--   \max\{\,|a|,\ |b|,\ |c|\,\} \;\le\; K \cdot \operatorname{rad}(abc)^{1+\varepsilon}.
--   $$
--
--   Because the bound is symmetric in the three terms, this form applies to an equation written as `a + b - c = 0` without first passing to positive integers; it is the form used when the signs of the terms are not fixed in advance. Restricting `a`, `b` and `c` to be positive recovers the usual form of the conjecture, so this statement is stronger than the goal of this mission.
--
--   **Formalization Note** The statement is the release's own declaration `Statements.abc_int`, copied verbatim. Coprimality is `IsCoprime a b` on integers; the left-hand side is the integer `max |a| (max |b| |c|)`, coerced to the reals; the radical is Mathlib's `UniqueFactorizationMonoid.radical` applied to the integer `a * b * c` and coerced to the reals before the real power is taken. All three terms are required to be nonzero, so the radical is never evaluated at zero.
-- source:
--   https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/Statements.lean#L88-L93 - abc-lean (https://github.com/lsernau/abc-lean), commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Apache-2.0, (c) 2026 Anthropic, PBC; a rewriting of the public Lean release of Alpoge et al. (https://math.mit.edu/~drew/alpoge-anon-claude/). The Lean text and its comments were written by Claude (AI); the simplification is by Luke Sernau, with Claude.

import Mathlib
open UniqueFactorizationMonoid

namespace AbcLean.Goal
theorem abc_int :
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b = c →
      (max |a| (max |b| |c|) : ℤ) ≤ K * (radical (a * b * c) : ℤ) ^ (1 + ε) := by sorry
end AbcLean.Goal
