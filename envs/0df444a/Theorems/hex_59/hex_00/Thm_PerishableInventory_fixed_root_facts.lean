-- Prove2me | Theorems.hex_59.hex_00.Thm_PerishableInventory_fixed_root_facts
-- name    : PerishableInventory.fixed_root_facts
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T00:43:43.441662+00:00
-- url     : https://prove2.me/theorems/5900e624-7de7-5856-818a-3d3328f34bd3
-- title:
--   Eq. (4): $\psi(x)=e(1-x)x^{x/(1-x)}$ has one root $x_\star=0.351580\ldots$ in $(0,1)$, and $\gamma_\star=1/(1-x_\star)=1.542211\ldots$
-- statement:
--   Let $\psi(x)=e(1-x)\,x^{x/(1-x)}$ for $0<x<1$, the function of eq. (4) of the paper. Then:
--
--   1. for every $c$ with $0<c\le1$, the equation $\psi(x)=c$ has exactly one solution $x$ in $(0,1)$;
--   2. the solution $x_\star$ of $\psi(x_\star)=1$ satisfies $0.351580<x_\star<0.351581$, so that $\gamma_\star=1/(1-x_\star)$ satisfies $1.542211<\gamma_\star<1.542212$, and $18.2677<1/(3x_\star-1)<18.2678$.
--
--   The paper shows that $\psi$ decreases continuously from $e$ to $0$ on $(0,1)$, since $(\log\psi)'(x)=\log(x)/(1-x)^2<0$, which gives part 1. Part 1 with $c=1$ gives the constant $x_\star$ of Theorem 1, and with $c=k/L$ the constant $x_L$ of eq. (9). Part 2 gives the digits stated in eq. (4) and after Proposition 3; in particular $\gamma_\star<1.543$. The paper also notes a simpler certificate for the last fact: $\psi(19/54)<1$ follows by raising to the power 35 and using $e<2.72$, so $x_\star<19/54$ and $\gamma_\star<54/35<1.543$.
--
--   **Formalization Note** The power $x^{x/(1-x)}$ is `Real.rpow`, and the decimal bounds are stated with rational numbers.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4, eq. (4), p. 9; discussion after Proposition 3, p. 14; Online Appendix B.1, end of the proof of Theorem 1, pp. ec12-ec13.

import Mathlib

namespace PerishableInventory

theorem fixed_root_facts :
    (∀ c : ℝ, 0 < c → c ≤ 1 →
      ∃! x : ℝ, (0 < x ∧ x < 1) ∧ Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = c) ∧
    ∀ x : ℝ, 0 < x → x < 1 → Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1 →
      ((351580 : ℝ) / 1000000 < x ∧ x < 351581 / 1000000) ∧
        ((1542211 : ℝ) / 1000000 < 1 / (1 - x) ∧ 1 / (1 - x) < 1542212 / 1000000) ∧
        ((182677 : ℝ) / 10000 < 1 / (3 * x - 1) ∧ 1 / (3 * x - 1) < 182678 / 10000) := by sorry

end PerishableInventory
