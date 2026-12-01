-- Prove2me | Theorems.hex_73.hex_59.Thm_Bathtub_setLIntegral_le_of_level
-- name    : Bathtub.setLIntegral_le_of_level
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:16:06.508438+00:00
-- url     : https://prove2.me/theorems/7359f61b-c014-5341-bb7b-d25098c0d03a
-- title:
--   Bathtub exchange inequality for upper level sets
-- statement:
--   Let $\mu$ be a finite measure on a measurable space $X$, let $g:X\to[0,+\infty]$ be any function, let $A,B\subseteq X$ be measurable sets and let $t\in[0,+\infty]$. Suppose that, for $\mu$-almost every $x$,
--
--   1. $g(x)\ge t$ whenever $x\in A\setminus B$, and
--   2. $g(x)\le t$ whenever $x\in B\setminus A$,
--
--   and that either $\mu(B)\le\mu(A)$ or $t=0$. Then
--
--   $$\int_B g\,d\mu \le \int_A g\,d\mu .$$
--
--   This is the exchange step of the bathtub principle: an upper level set $A$ of a weight $g$ maximizes $\int_A g$ among all measurable sets of no larger mass. No integrability of $g$ is required, since all integrals are taken in $[0,+\infty]$. In the retailer capacity problem it shows that an allocation filling capacity with the products of highest marginal profitability is optimal among all measurable allocations.
-- source:
--   Standard bathtub principle exchange argument, e.g. Lieb and Loss, Analysis (2nd ed., AMS 2001), Theorem 1.14 (bathtub principle); used in the capacity-allocation step of Hervas-Drane and Shelegia, Retailer-Led Marketplaces, Management Science (2025), doi:10.1287/mnsc.2023.00315, Appendix A, proof of Proposition 2.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set

namespace Bathtub

/-- Bathtub exchange inequality: if `g ≥ t` (a.e.) on `a \ b`, `g ≤ t` (a.e.) on `b \ a`, and
`b` has no more mass than `a` (or `t = 0`), then the integral of `g` over `b` does not exceed the
integral over `a`. -/
theorem setLIntegral_le_of_level {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (g : α → ENNReal) (a b : Set α) (ha : MeasurableSet a)
    (hb : MeasurableSet b) (t : ENNReal)
    (hin : ∀ᵐ x ∂μ, x ∈ a → x ∉ b → t ≤ g x)
    (hout : ∀ᵐ x ∂μ, x ∈ b → x ∉ a → g x ≤ t)
    (hmass : μ b ≤ μ a ∨ t = 0) :
    ∫⁻ x in b, g x ∂μ ≤ ∫⁻ x in a, g x ∂μ := by sorry

end Bathtub
