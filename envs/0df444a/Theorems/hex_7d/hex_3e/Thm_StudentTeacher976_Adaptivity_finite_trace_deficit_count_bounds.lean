-- Prove2me | Theorems.hex_7d.hex_3e.Thm_StudentTeacher976_Adaptivity_finite_trace_deficit_count_bounds
-- name    : StudentTeacher976.Adaptivity.finite_trace_deficit_count_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:34:37.328709+00:00
-- url     : https://prove2.me/theorems/7d3ee748-0824-55d4-9215-aa034a9c8da0
-- title:
--   Finite deficit bounds and the short-versus-full partition
-- statement:
--   Let $F$ be a finite family, let $k$ be a nonnegative integer, and let $\ell(a)\le k$ be the length assigned to each $a\in F$. Write
--
--   $$S=\{a\in F:\ell(a)<k\},\qquad T=\{a\in F:\ell(a)=k\}.$$
--
--   Then
--
--   $$|S|\le\sum_{a\in F}(k-\ell(a))\le k|S|,\qquad |S|+|T|=|F|.$$
--
--   Thus the number of short objects is bounded by total deficit, while total deficit is bounded by the budget times that count. This finite counting interface converts actual teacher-trace deficit estimates into full-run density estimates. It also includes empty families and the zero-budget case.
-- source:
--   Derived finite counting interface for Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20, omitted-coordinate credits k minus actual trace length and the subsequent incidence averaging; used in the quantitative full-run density strengthening of the p21 advice contradiction.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
set_option autoImplicit false
open scoped BigOperators

theorem StudentTeacher976.Adaptivity.finite_trace_deficit_count_bounds {α : Type*} [DecidableEq α] (F : Finset α) (ℓ : α → ℕ) (k : ℕ)
    (hbound : ∀ a ∈ F, ℓ a ≤ k) :
    (F.filter fun a => ℓ a < k).card ≤ ∑ a ∈ F, (k-ℓ a) ∧
    (∑ a ∈ F, (k-ℓ a)) ≤ k*(F.filter fun a => ℓ a < k).card ∧
    (F.filter fun a => ℓ a < k).card+(F.filter fun a => ℓ a = k).card = F.card := by sorry
