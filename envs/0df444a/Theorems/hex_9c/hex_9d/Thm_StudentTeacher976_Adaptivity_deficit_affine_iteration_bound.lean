-- Prove2me | Theorems.hex_9c.hex_9d.Thm_StudentTeacher976_Adaptivity_deficit_affine_iteration_bound
-- name    : StudentTeacher976.Adaptivity.deficit_affine_iteration_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:17:12.408483+00:00
-- url     : https://prove2.me/theorems/9c9d67b8-cedb-58c8-b09d-9010a5ea3a92
-- title:
--   Deficit-sensitive affine residual iteration with an independent fixed point
-- statement:
--   Let $n,k,d,b$ be nonnegative integers with $1\le d\le k$. Let $N_t$ be a sequence of nonnegative integers such that
--
--   $$
--   N_0\le2^n,\qquad
--   kN_{t+1}\le(k-d)N_t+db\quad(t\ge0).
--   $$
--
--   Then
--
--   $$
--   N_{\left(\left\lfloor\frac{k-d}{d}\right\rfloor+1\right)(n+1)}\le b.
--   $$
--
--   The sequence need not be assumed monotone. The fixed-point threshold $b$ is independent of the contraction deficit $d$.
--
--   This generalizes the affine residual iteration in Section3.1. The source parameters are $d=1$ and $b=k-1$, giving its bound after $k(n+1)$ steps. Larger deficits allow a smaller block count, as in the quantitative good-pair density refinement.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p.20, geometric iteration of the residual recurrence N_(t+1)≤((k-1)/k)N_t+(k-1)/k and polynomial stopping bound. Derived generalization to contraction deficit d and fixed-point threshold b; d=1,b=k-1 recovers the published source recurrence and the platform unit-deficit iteration interface.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.deficit_affine_iteration_bound (n k d b : ℕ) (hk : 0<k) (hd : 0<d) (hdk : d≤k)
    (N : ℕ→ℕ) (hN : N 0≤2^n)
    (hstep : ∀t,k*N (t+1)≤(k-d)*N t+d*b) :
    N (((k-d)/d+1)*(n+1))≤b := by sorry
