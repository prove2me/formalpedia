-- Prove2me | Theorems.hex_b3.hex_97.Thm_ChoresWMMS_claim_2_equations
-- name    : ChoresWMMS.claim_2_equations
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:14:29.894891+00:00
-- url     : https://prove2.me/theorems/b3977878-9633-58ca-b835-aa1ee7470d68
-- title:
--   Claim 2 proof: $\frac{3w-w/2^p}{w/2^p}=3\cdot2^p-1$ and $\frac{qv-v/2^p}{v/2^p}=q2^p-1$
-- statement:
--   These are the two displayed equations in the proof of Claim 2 (Section 4.1).
--
--   Let $A_{i,j}=\{o_1,\dots,o_t\}$ be the bundle of agent $a_{i,j}$ produced by Algorithm 1 on a canonical instance, in allocation order. The proof shows by induction that $3w_i-v_{i,j}([1,h])$ is a nonnegative integer multiple of $v_{i,j}(o_h)$.
--
--   1. **Base case.** Since $v_{i,j}(o_1)=w_i/2^p$ for some integer $p\ge0$,
--   $$\frac{3w_i-v_{i,j}(o_1)}{v_{i,j}(o_1)}=\frac{3w_i-\frac{w_i}{2^p}}{\frac{w_i}{2^p}}=3\cdot2^p-1 .$$
--   2. **Induction step.** If $3w_i-v_{i,j}([1,h-1])=q\cdot v_{i,j}(o_{h-1})$ with $q\in\mathbb N$, and $v_{i,j}(o_h)=v_{i,j}(o_{h-1})/2^p$, then
--   $$\frac{3w_i-v_{i,j}([1,h])}{v_{i,j}(o_h)}=\frac{q\cdot v_{i,j}(o_{h-1})-\frac{v_{i,j}(o_{h-1})}{2^p}}{\frac{v_{i,j}(o_{h-1})}{2^p}}=q\cdot2^p-1 .$$
--   3. **The multipliers are natural numbers.** $3\cdot2^p-1$ is a natural number and at least $2$. If $q\ge1$, then $q\cdot2^p-1$ is a natural number; here $q\ge1$ holds because $o_h$ is allocated only while the cost is below $3w_i$.
--
--   Hence the quotient stays a nonnegative integer throughout the run, which gives $v_{i,j}(A_{i,j})\le 3w_i$.
--
--   **Formalization Note** The statement is purely arithmetic, with $w=w_i>0$ and $v=v_{i,j}(o_{h-1})>0$. Item 3 states that the natural-number subtractions $3\cdot2^p-1$ and $q\cdot2^p-1$ cast to the corresponding real numbers. The full invariant is the platform theorem `ChoresWMMS.claim_2_invariant`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.1, pp. 9-10, proof of Claim 2: '(3w_i - v_{i,j}(o_1))/v_{i,j}(o_1) = (3w_i - w_i/2^p)/(w_i/2^p) = 3*2^p - 1' and '(3w_i - v_{i,j}([1,h]))/v_{i,j}(o_h) = (q*v_{i,j}(o_{h-1}) - v_{i,j}(o_{h-1})/2^p)/(v_{i,j}(o_{h-1})/2^p) = q*2^p - 1'

import Mathlib

namespace ChoresWMMS

theorem claim_2_equations :
    (∀ (w : ℝ) (p : ℕ), 0 < w → (3 * w - w / 2 ^ p) / (w / 2 ^ p) = 3 * 2 ^ p - 1) ∧
    (∀ (v : ℝ) (q p : ℕ), 0 < v →
      ((q : ℝ) * v - v / 2 ^ p) / (v / 2 ^ p) = (q : ℝ) * 2 ^ p - 1) ∧
    (∀ p : ℕ, ((3 * 2 ^ p - 1 : ℕ) : ℝ) = 3 * 2 ^ p - 1 ∧ 2 ≤ 3 * 2 ^ p - 1) ∧
    (∀ q p : ℕ, 1 ≤ q → ((q * 2 ^ p - 1 : ℕ) : ℝ) = (q : ℝ) * 2 ^ p - 1) := by sorry

end ChoresWMMS
