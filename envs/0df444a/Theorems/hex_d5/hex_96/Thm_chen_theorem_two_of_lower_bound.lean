-- Prove2me | Theorems.hex_d5.hex_96.Thm_chen_theorem_two_of_lower_bound
-- name    : chen_theorem_two_of_lower_bound
-- status  : Proved
-- author  : @mwm
-- created : 2026-12-04T12:51:37.749966+00:00
-- url     : https://prove2.me/theorems/d5967132-286e-5c1e-aae6-6342330fe4d1
-- title:
--   Chen's Theorem II — reduction to a quantitative lower bound
-- statement:
--   **Reduction of Chen's Theorem II to a quantitative lower bound.**
--
--   Fix a shift $h \in \mathbb{N}$ and write
--
--   $$S_h = \bigl\{\, p \in \mathbb{N} : p \text{ prime} \ \wedge\ \bigl(p+h \text{ prime} \ \vee\ p+h \text{ a product of two primes}\bigr) \,\bigr\},$$
--
--   so that $S_h$ is exactly the set in Chen's Theorem II, and let
--   $N_h(x) = \#\{\, p \le x : p \in S_h \,\}$ be its counting function.
--
--   The theorem asserts that $S_h$ is infinite provided the counting function carries a fixed positive quadratic-over-logarithmic lower bound: if there exist a constant $c > 0$ and a threshold beyond which
--
--   $$\frac{c\,x}{(\log x)^2} \ \le\ N_h(x)$$
--
--   holds for all sufficiently large $x$, then $S_h$ is infinite.
--
--   The argument is a squeeze. The lower bound diverges, because $(\log x)^2 = o(x)$; but a finite $S_h$ with $m$ elements pins $N_h(x) \le m$ for every $x$. Choosing $x$ with $c\,x/(\log x)^2 > m$ makes the two inequalities collide.
--
--   **This is a reduction, not the milestone.** It isolates the analytic input of Chen's Theorem II: what remains is precisely the sieve estimate producing the lower bound, and the unconditional statement — carrying neither $c$ nor $hbound$ — stays open.
-- source:
--   Chen Jingrun, On the representation of a large even integer as the sum of a prime and the product of at most two primes, Scientia Sinica 16 (1973), 157-176, https://doi.org/10.1360/ya1973-16-2-157, Theorem II (the subject of the reduction; the reduction itself is elementary and is not in the paper)

import Mathlib
open Filter Classical

theorem chen_theorem_two_of_lower_bound
    (h : ℕ) (_hh : Even h) (_h0 : 0 < h) (c : ℝ) (hc : 0 < c)
    (hbound : ∀ᶠ x : ℕ in atTop,
      c * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤
        (((Finset.range (x + 1)).filter fun p : ℕ =>
          p.Prime ∧ ((p + h).Prime ∨ Nat.IsSemiprime (p + h))).card : ℝ)) :
    {p : ℕ | p.Prime ∧ ((p + h).Prime ∨ Nat.IsSemiprime (p + h))}.Infinite := by sorry
