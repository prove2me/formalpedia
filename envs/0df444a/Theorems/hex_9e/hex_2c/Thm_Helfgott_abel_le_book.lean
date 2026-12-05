-- Prove2me | Theorems.hex_9e.hex_2c.Thm_Helfgott_abel_le_book
-- name    : Helfgott.abel_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T10:02:48.497962+00:00
-- url     : https://prove2.me/theorems/9e2cc152-7e26-57e6-9188-0b32058b3135
-- title:
--   Discrete Abel summation inequality (no integrals)
-- statement:
--   ## Discrete Abel summation inequality (no integrals)
--
--   The terminal, purely discrete step of the minor-arc structure bound: if $g$ is non-increasing
--   and non-negative on $[a,b]$ and the partial sums $\sum_{a\le m\le n} f(m)$ are bounded by $F(n)$,
--   then
--   $$\sum_{a\le n\le b} f(n)g(n)\le g(a)F(a)+\sum_{a<n\le b} g(n)(F(n)-F(n-1)).$$
--   This is `abel_le` of calr3/ternary-goldbach `MinorArcs/Prop1312.lean`, the discrete form of
--   Helfgott Lemma 13.1.1. It contains no integrals — the endpoint of peeling the integral chain.
-- source:
--   calr3/ternary-goldbach MinorArcs/Prop1312.lean: abel_le.

import Mathlib
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem abel_le_book {f g F : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hg : ∀ n, a ≤ n → n < b → g (n + 1) ≤ g n) (hg0 : 0 ≤ g b)
    (hS : ∀ n, a ≤ n → n ≤ b → ∑ m ∈ Finset.Icc a n, f m ≤ F n) :
    ∑ n ∈ Finset.Icc a b, f n * g n ≤
      g a * F a + ∑ n ∈ Finset.Ioc a b, g n * (F n - F (n - 1)) := by sorry

end Helfgott
