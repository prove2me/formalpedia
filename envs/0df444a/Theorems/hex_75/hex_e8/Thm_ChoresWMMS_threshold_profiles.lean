-- Prove2me | Theorems.hex_75.hex_e8.Thm_ChoresWMMS_threshold_profiles
-- name    : ChoresWMMS.threshold_profiles
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:53:07.518798+00:00
-- url     : https://prove2.me/theorems/75e8fc73-3be1-5f0c-a772-d72bd6b7f06c
-- title:
--   Threshold profiles $\omega(t)$, $R(t)$: monotonicity and $\int_0^\infty R=\sum_i\lambda_iw_i$ (eq. (10))
-- statement:
--   These are the elementary properties of the threshold profiles of the dual multipliers used in the multiscale WMMS upper bound.
--
--   Let $N$ be a finite set of agents with positive weights $w_i>0$ and nonnegative dual multipliers $\lambda_i\ge 0$. For $t\in\mathbb R$ define
--   $$
--   \omega(t)=\max\{w_i:\lambda_i\le t\},\qquad R(t)=\sum_{i:\,\lambda_i>t} w_i ,
--   $$
--   where the maximum of the empty set is $0$. Thus $\omega(t)$ is the largest weight among agents whose multiplier is at most $t$, and $R(t)$ is the total weight of agents whose multiplier exceeds $t$. Then:
--
--   1. $\omega$ is nondecreasing and $R$ is nonincreasing;
--   2. for every $t$,
--   $$
--   \sum_{i:\,w_i>\omega(t)} w_i\;\le\;R(t);
--   $$
--   3. the layer-cake identity holds:
--   $$
--   \int_0^\infty R(t)\,dt=\sum_{i\in N}\lambda_i w_i = W .
--   $$
--
--   These are the statements accompanying eq. (9) and eq. (10) of the source. Item 2 says that bins heavier than $\omega(t)$ belong to agents with $\lambda_j>t$. That turns the packing inequality at scale $t$ into a bound by $R(t)$. Item 3 converts integrals over the threshold $t$ into the dual objective $W$.
--
--   **Formalization Note** $\omega$ and $R$ are passed as functions together with their defining equations. The empty maximum is encoded by `dite` on nonemptiness of the filtered set, and the integral is the Lebesgue integral over $(0,\infty)$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4.1.3, eqs. (9)-(10), p. 8; mission resource companion to arXiv:2510.06581v2.

import Mathlib

namespace ChoresWMMS

open Finset MeasureTheory

theorem threshold_profiles {N : Type} [Fintype N] (w lam : N → ℝ) (hw : ∀ i, 0 < w i)
    (hlam : ∀ i, 0 ≤ lam i) (ω R : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (hR : ∀ t, R t = ∑ i ∈ univ.filter (fun i => t < lam i), w i) :
    Monotone ω ∧ Antitone R ∧
      (∀ t, ∑ i ∈ univ.filter (fun i => ω t < w i), w i ≤ R t) ∧
      ∫ t in Set.Ioi (0 : ℝ), R t = ∑ i, lam i * w i := by sorry

end ChoresWMMS
