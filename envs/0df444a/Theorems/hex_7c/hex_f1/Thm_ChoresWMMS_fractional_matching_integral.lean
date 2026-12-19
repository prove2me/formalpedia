-- Prove2me | Theorems.hex_7c.hex_f1.Thm_ChoresWMMS_fractional_matching_integral
-- name    : ChoresWMMS.fractional_matching_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:02:33.361287+00:00
-- url     : https://prove2.me/theorems/7cf16135-8517-5fe4-a63a-ee2b3f32837c
-- title:
--   Saturating fractional matching $\Rightarrow$ integral matching on its support
-- statement:
--   Integrality of bipartite matching: a fractional matching that saturates one side yields an integral matching of that side along its support.
--
--   Let $L$ and $R$ be finite sets (chores and slots), and let $y:L\times R\to\mathbb R_{\ge0}$ be a fractional matching that saturates $L$:
--   $$
--   \sum_{r\in R}y_{lr}=1\ \ (l\in L),\qquad \sum_{l\in L}y_{lr}\le1\ \ (r\in R).
--   $$
--   Then there is an injective map $f:L\to R$ with $y_{l f(l)}>0$ for every $l$. In other words, there is an integral matching covering every $l\in L$ that uses only edges in the support of $y$.
--
--   In the proof of the additive assignment rounding (Lemma 4.9) this is the step "This is a fractional matching saturating every chore. The integrality of bipartite matching ... therefore gives an integral matching saturating every chore". Each chore is then assigned to the owner of its matched slot, using only supported assignment edges.
--
--   **Formalization Note** The matching is an injective function on $L$; using only supported edges is expressed as $y_{l f(l)}>0$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.9, p. 10: 'This is a fractional matching saturating every chore. The integrality of bipartite matching (equivalently, a max-flow integrality theorem) therefore gives an integral matching saturating every chore.'

import Mathlib

namespace ChoresWMMS

open Finset

theorem fractional_matching_integral {L R : Type} [Fintype L] [Fintype R] [DecidableEq R] (y : L → R → ℝ)
    (hy0 : ∀ l r, 0 ≤ y l r) (hl : ∀ l, ∑ r, y l r = 1) (hr : ∀ r, ∑ l, y l r ≤ 1) :
    ∃ f : L → R, Function.Injective f ∧ ∀ l, 0 < y l (f l) := by sorry

end ChoresWMMS
