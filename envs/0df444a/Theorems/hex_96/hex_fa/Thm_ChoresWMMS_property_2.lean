-- Prove2me | Theorems.hex_96.hex_fa.Thm_ChoresWMMS_property_2
-- name    : ChoresWMMS.property_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:05:45.426505+00:00
-- url     : https://prove2.me/theorems/96fa981b-23f4-5a46-a2e4-e8ee676f785a
-- title:
--   Property 2 (Theorem 4): the cost-non-increasing exchange between $G_i$ and $G_{i+1}$
-- statement:
--   This is Property 2 in the proof of Theorem 4 (Appendix C.1): a local exchange between consecutive groups that does not increase any agent's cost.
--
--   Consider the instance of Theorem 4 with groups $G_1,\dots,G_k$ and item blocks $M_1,\dots,M_k$, where $M_j=M_j^1\cup M_j^2$ for $j\ge2$. Let $X=(f(a,e))$ be a fractional allocation: $0\le f(a,e)\le 1$ and $\sum_a f(a,e)=1$ for every item $e$. An agent's cost is $\sum_e v_a(e)f(a,e)$.
--
--   Let $a\in G_i$ and $b\in G_{i+1}$. Let $e$ be an item outside $M_1\cup\dots\cup M_{i+1}$, and let $e'\in M^2_{i+1}$. Then there is a fractional allocation $X'$ with the following three properties.
--
--   1. For every agent $c$,
--   $$
--   \sum_x v_c(x)\,f'(c,x)\;\le\;\sum_x v_c(x)\,f(c,x).
--   $$
--   2. Either $f'(a,e)=0$ or $f'(b,e')=0$.
--   3. $X'$ differs from $X$ only in the four entries $f(a,e)$, $f(b,e)$, $f(a,e')$ and $f(b,e')$.
--
--   Repeating this exchange gives the normal form of Observation 2, which Claim 13 assumes.
--
--   **Formalization Note.** Groups and blocks are 1-based as in the published definitions. "$e\notin M_1\cup\dots\cup M_{i+1}$" is `i + 1 < T4.itemGroup e`, and $e'\in M^2_{i+1}$ is `T4.isM2 (i+1) e' = true`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1 (Proof of Theorem 4), p. 32, Property 2

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

theorem property_2 (k : ℕ) [NeZero k] (X : FractionalAllocation (T4Agent k) (T4Item k))
    (i : ℕ) (a b : T4Agent k) (ha : T4.agentGroup a = i) (hb : T4.agentGroup b = i + 1)
    (e e' : T4Item k) (he : i + 1 < T4.itemGroup e) (he' : T4.isM2 (i + 1) e' = true) :
    ∃ X' : FractionalAllocation (T4Agent k) (T4Item k),
      (∀ c, fracCost (thm4Instance k) X' c ≤ fracCost (thm4Instance k) X c) ∧
      (X'.f a e = 0 ∨ X'.f b e' = 0) ∧
      (∀ c x, (c ≠ a ∧ c ≠ b) ∨ (x ≠ e ∧ x ≠ e') → X'.f c x = X.f c x) := by sorry

end ChoresWMMS
