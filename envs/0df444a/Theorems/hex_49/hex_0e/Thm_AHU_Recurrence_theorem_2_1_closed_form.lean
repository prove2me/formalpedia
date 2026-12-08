-- Prove2me | Theorems.hex_49.hex_0e.Thm_AHU_Recurrence_theorem_2_1_closed_form
-- name    : AHU.Recurrence.theorem_2_1_closed_form
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:08.955797+00:00
-- url     : https://prove2.me/theorems/490eb790-f001-5ca0-9fc7-bf2bbef52b20
-- title:
--   Theorem 2.1, proof (closed form) — $T(n)=bn\sum_{i=0}^{\log_c n}(a/c)^i$ for $n$ a power of $c$
-- statement:
--   Let $a,b,c$ be nonnegative real constants with $c>1$, and let $T$ be a real function satisfying the recurrence
--   $$T(n)=\begin{cases} b, & n=1,\\ aT(n/c)+bn, & n>1,\end{cases}$$
--   for $n$ a power of $c$. Then for every power $n=c^k$ ($k=0,1,2,\dots$) of $c$,
--   $$T(n)=bn\sum_{i=0}^{\log_c n} r^i,\qquad r=a/c,$$
--   i.e. $T(c^k)=b\,c^k\sum_{i=0}^{k}(a/c)^i$.
--
--   Differences from the source:
--   - reading: $c$ a nonnegative constant, $n$ ranging over the powers of $c$ → $c>1$; reason: the recurrence's case $n>1$ for $n$ a power of $c$ and the subproblem size $n/c$ presuppose $c>1$; for $c\in\{0,1\}$ the powers of $c$ form a finite set (the subproblem size $n/c$ is undefined or not smaller) and the statement is empty; for $0<c<1$ no power of $c$ exceeds $1$, so the recurrence determines $T$ only at $n=1$ and the claimed identity fails (take $T(c^k)=k\,c^{-k}$ for $k\ge1$). Source context (p. 65: "divide problems of any size as nearly into $c$ equal parts as possible", "the smallest power of $c$ equal to or greater than $n$") fixes $c>1$.
--   - encoding: $T$ defined on the powers of $c$ → `T : ℝ → ℝ` with hypotheses `T 1 = b` and `T (c^(k+1)) = a * T (c^(k+1) / c) + b * c^(k+1)` for all `k : ℕ`; values of `T` off the powers of $c$ are unconstrained and do not appear; reason: the powers $c^k$, $k\ge1$, are exactly the powers of $c$ greater than $1$ when $c>1$; same instances.
--   - encoding: the upper summation limit $\log_c n$ → `k` for `n = c^k`; reason: $\log_c c^k=k$; same instances.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 2.1, proof (closed form), p. 64

import Mathlib

namespace AHU.Recurrence

/-- **Theorem 2.1, proof (closed form)** (Aho–Hopcroft–Ullman 1974, p. 64). Let `a, b, c` be
nonnegative constants with `c > 1`, and let `T` satisfy the recurrence `T(n) = b` for `n = 1`,
`T(n) = a T(n/c) + b n` for `n > 1`, for `n` a power of `c`. If `n = c^k` is a power of `c`, then
`T(n) = b n ∑_{i=0}^{log_c n} r^i` with `r = a/c` (here `log_c n = k`). -/
theorem theorem_2_1_closed_form {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 < c)
    (T : ℝ → ℝ) (hT1 : T 1 = b)
    (hT : ∀ k : ℕ, T (c ^ (k + 1)) = a * T (c ^ (k + 1) / c) + b * c ^ (k + 1)) :
    ∀ k : ℕ, T (c ^ k) = b * c ^ k * ∑ i ∈ Finset.range (k + 1), (a / c) ^ i := by sorry

end AHU.Recurrence
