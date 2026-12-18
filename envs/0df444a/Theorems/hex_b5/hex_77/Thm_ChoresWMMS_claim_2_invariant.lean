-- Prove2me | Theorems.hex_b5.hex_77.Thm_ChoresWMMS_claim_2_invariant
-- name    : ChoresWMMS.claim_2_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:04:03.327577+00:00
-- url     : https://prove2.me/theorems/b577edba-c1b9-5b39-8489-6832f05b78e9
-- title:
--   Claim 2 invariant: $3w_i-v_{i,j}([1,h])$ is a non-negative multiple of $v_{i,j}(o_h)$
-- statement:
--   This is the inductive invariant in the proof of Claim 2 (Section 4, p. 9), stated for the sequence of costs an agent receives.
--
--   Let $\omega>0$ and let $w=\omega/2^r$ be the agent's weight. Let $o_0,o_1,\dots,o_{t-1}$ be the costs, to this agent, of the items she receives, in the order of allocation. Assume:
--
--   1. each cost is a power-of-$\tfrac12$ fraction of $\omega$: $o_s=\omega/2^{p_s}$ with $p_s\in\mathbb N$ (normalized valuations);
--   2. each item is received while active: $o_s\le w$;
--   3. costs are non-increasing, $o_{s+1}\le o_s$ (IDO order);
--   4. the agent receives item $s$ only while her current cost is below $3w$: $\sum_{u<s}o_u<3w$.
--
--   Then for every $h<t$ there is a non-negative integer $q_h$ with
--
--   $$
--   3w-\sum_{s\le h}o_s=q_h\cdot o_h,
--   $$
--
--   and in particular $\sum_{s\le h}o_s\le 3w$.
--
--   This is the statement "after allocating $o_h$ to $a_{i,j}$, $3w_i-v_{i,j}([1,h])$ is a non-negative multiple of $v_{i,j}(o_h)$", which shows that Algorithm 1 never gives an agent more than $3w_i$. When an agent exits, her cost is therefore exactly $3\,\mathrm{WMMS}_i$.
--
--   **Formalization Note.** Items are indexed from $0$, and $\omega$ plays the role of the largest weight $w_1$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, pp. 9-10, proof of Claim 2: 'it suffices to show that after allocating o_h to a_{i,j}, 3w_i - v_{i,j}([1,h]) is a non-negative multiple of v_{i,j}(o_h)', proved by induction (3*2^p - 1 and q*2^p - 1)

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace ChoresWMMS

open Finset

theorem claim_2_invariant (ω : ℝ) (hω : 0 < ω) (r : ℕ) (o : ℕ → ℝ) (t : ℕ)
    (hdy : ∀ s < t, ∃ p : ℕ, o s = ω / 2 ^ p)
    (hle : ∀ s < t, o s ≤ ω / 2 ^ r)
    (hmono : ∀ s, s + 1 < t → o (s + 1) ≤ o s)
    (hpre : ∀ h < t, ∑ s ∈ range h, o s < 3 * (ω / 2 ^ r)) :
    ∀ h < t, (∃ q : ℕ, 3 * (ω / 2 ^ r) - ∑ s ∈ range (h + 1), o s = q * o h) ∧
      ∑ s ∈ range (h + 1), o s ≤ 3 * (ω / 2 ^ r) := by sorry

end ChoresWMMS
