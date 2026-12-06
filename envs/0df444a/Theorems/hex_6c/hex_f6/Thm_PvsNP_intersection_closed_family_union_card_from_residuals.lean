-- Prove2me | Theorems.hex_6c.hex_f6.Thm_PvsNP_intersection_closed_family_union_card_from_residuals
-- name    : PvsNP.intersection_closed_family_union_card_from_residuals
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T22:00:26.849102+00:00
-- url     : https://prove2.me/theorems/6cf646dc-84f9-5455-b459-2121fc3345d4
-- title:
--   Exact union cardinality from the distinct intersections
-- statement:
--   Let $\mathcal F$ be a finite family of finite sets closed under intersections of pairs. For each member $A$, assign an integer $r(A)$ satisfying
--
--   $$
--   |A|=r(A)+\sum_{B\in\mathcal F,\,B\subsetneq A}r(B).
--   $$
--
--   Then the cardinality of the union of the family is $\sum_{A\in\mathcal F}r(A)$. There is no bound on how many sets may contain a point. The formula permits exact coverage checks from a compact list of distinct intersections, even with heavily overlapping regions.
-- source:
--   Gian-Carlo Rota, On the Foundations of Combinatorial Theory I: Theory of Möbius Functions (1964), https://doi.org/10.1007/BF00531932. The finite intersection-closed formulation applies Möbius inversion to coverage.

import Mathlib

open scoped BigOperators

set_option autoImplicit false

theorem PvsNP.intersection_closed_family_union_card_from_residuals {Point : Type} [DecidableEq Point] (family : Finset (Finset Point))
    (closed : ∀ a ∈ family, ∀ b ∈ family, a ∩ b ∈ family)
    (residual : Finset Point → ℤ)
    (recurrence : ∀ a ∈ family,
      (a.card : ℤ) = residual a + ∑ b ∈ family.filter (· ⊂ a), residual b) :
    ((family.biUnion id).card : ℤ) = ∑ a ∈ family, residual a := by sorry
