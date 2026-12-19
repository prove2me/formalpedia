-- Prove2me | Theorems.hex_7f.hex_8f.Thm_MethodOfTypes_multinomial_prob_lower
-- name    : MethodOfTypes.multinomial_prob_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:16:33.783519+00:00
-- url     : https://prove2.me/theorems/7f8fd7c7-030c-51a8-a8e5-05ee3dcf6b96
-- title:
--   Method of types: $P_f(c)\ge (n+1)^{-|\mathcal D|}e^{-n\chi^2(c/n\,\|\,f)}$
-- statement:
--   A lower bound of method-of-types type for the probability of a single count vector under the multinomial law.
--
--   Let $\mathcal D$ be a finite set, let $f$ be a probability vector on $\mathcal D$, and let $c=(c_d)_{d\in\mathcal D}$ be a vector of nonnegative integers with total $n=\sum_d c_d$, such that $c_d=0$ whenever $f(d)=0$. Write $p=c/n$ for its empirical distribution. The probability that $n$ independent draws from $f$ have counts exactly $c$ satisfies
--
--   $$\binom{n}{c}\prod_{d\in\mathcal D}f(d)^{c_d}\;\ge\;\frac{1}{(n+1)^{|\mathcal D|}}\exp\!\Big(-n\,\chi^2(p\,\|\,f)\Big),\qquad \chi^2(p\,\|\,f)=\sum_{d}\frac{(p_d-f(d))^2}{f(d)},$$
--
--   where $\binom{n}{c}=n!/\prod_d c_d!$ is the multinomial coefficient. Terms with $f(d)=0$ contribute $0$ to $\chi^2$, and for $n=0$ both sides equal $1$.
--
--   This is the classical lower bound $P_f(c)\ge(n+1)^{-|\mathcal D|}e^{-n\,D(p\|f)}$ for type classes, combined with $D(p\|f)\le\chi^2(p\|f)$. It quantifies that count vectors at distance $O(\kappa)$ from the mean have probability at least $e^{-O(\kappa^2)n}$ up to a polynomial factor. Such lower large-deviation estimates complement Chernoff-type upper bounds when comparing the masses of different regions of the type space.
--
--   **Formalization Note** The multinomial coefficient is `Nat.multinomial Finset.univ c`. The empirical frequency $c_d/n$ and the ratio $(\cdot)^2/f(d)$ use Lean's real division, so the cases $n=0$ and $f(d)=0$ are covered by the convention $x/0=0$.
-- source:
--   Cover & Thomas, Elements of Information Theory (2nd ed.), Theorem 11.1.4 (size of a type class, p. 354) and Theorem 11.1.3 / Lemma 11.6.1; combined with D(p||f) <= chi^2(p||f) (log x <= x - 1)

import Mathlib

namespace MethodOfTypes

theorem multinomial_prob_lower {D : Type*} [Fintype D] [DecidableEq D] (f : D → ℝ)
    (hf0 : ∀ d, 0 ≤ f d) (hf1 : ∑ d, f d = 1) (c : D → ℕ) (hc : ∀ d, f d = 0 → c d = 0) :
    ((((∑ d, c d : ℕ) : ℝ) + 1) ^ Fintype.card D)⁻¹ *
        Real.exp (-(((∑ d, c d : ℕ) : ℝ) *
          ∑ d, ((c d : ℝ) / (∑ d', c d' : ℕ) - f d) ^ 2 / f d)) ≤
      (Nat.multinomial Finset.univ c : ℝ) * ∏ d, f d ^ c d := by sorry

end MethodOfTypes
