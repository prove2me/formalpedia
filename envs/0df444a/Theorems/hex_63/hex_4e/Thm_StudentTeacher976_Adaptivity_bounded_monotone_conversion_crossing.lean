-- Prove2me | Theorems.hex_63.hex_4e.Thm_StudentTeacher976_Adaptivity_bounded_monotone_conversion_crossing
-- name    : StudentTeacher976.Adaptivity.bounded_monotone_conversion_crossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:43:58.572634+00:00
-- url     : https://prove2.me/theorems/634ec71b-3273-5b7b-b6fa-95db30bd7964
-- title:
--   A monotone size gap reaches zero before becoming negative
-- statement:
--   This is the discrete crossing step in AppendixA's exact input-size conversion.
--
--   Let $g:\mathbb N\to\mathbb N$ be nondecreasing, and let $n,B\in\mathbb N$. Suppose $g(n)\ge1$, $B>0$, and $g(nB)\le B$. Then there is a positive integer $k\le B$ satisfying
--
--   $$
--   k=g(nk).
--   $$
--
--   Equivalently, the signed gap $h_n(k)=g(nk)-k$ has a zero in the interval from $1$ to $B$. This isolates the finite crossing argument from the separate sublinear estimate used to obtain an endpoint $B$. The statement also covers a zero gap at either endpoint. No computability, unboundedness or real-exponent hypothesis is needed for this finite step.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, AppendixA pp39–40, final positive-to-negative crossing argument for h_n(k)=g(nk)-k; finite endpoint form.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.bounded_monotone_conversion_crossing (g : ℕ → ℕ) (hg : Monotone g)
    (n B : ℕ) (hpos : 1 ≤ g n) (hB : 0 < B) (hend : g (n * B) ≤ B) :
    ∃ k, 0 < k ∧ k ≤ B ∧ k = g (n * k) := by sorry
