-- Prove2me | Theorems.hex_aa.hex_82.Thm_ChoresWMMS_chores_have_eligible_edge
-- name    : ChoresWMMS.chores_have_eligible_edge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:04:36.153153+00:00
-- url     : https://prove2.me/theorems/aa8269b0-f3ed-5804-98e9-f39040a545cc
-- title:
--   Every chore is $\rho$-eligible for a heaviest agent (packing promise)
-- statement:
--   Under the packing promise, every chore is eligible for a heaviest agent.
--
--   Let $N$ be a finite nonempty set of agents with weights $w_i>0$, and let $c_{ih}\ge0$ be normalized costs satisfying the packing promise (2): for every agent $i$ there is an integral assignment $B^i:M\to N$ (the row-$i$ packing) with
--   $$
--   c_i\big(B^i_j\big)=\sum_{h:\,B^i(h)=j}c_{ih}\le w_j\qquad(j\in N).
--   $$
--   Let $\rho\ge1$. Then there is an agent $i$ of maximum weight, $w_i=w^*$, such that
--   $$
--   c_{ih}\le\rho\,w_i\qquad\text{for every chore }h,
--   $$
--   that is, every chore has an eligible edge $(i,h)\in E_\rho=\{(i,h):c_{ih}\le\rho w_i\}$.
--
--   This justifies the claim in the proof of the dual feasibility criterion (Lemma 4.3) that the auxiliary load-minimization LP "is feasible because each chore has an eligible edge". It also explains why every chore can be covered in the fractional assignment of Algorithm 1.
--
--   **Formalization Note** The row packings are given as functions `B i : M → N`; the conclusion also records that the chosen agent has maximum weight.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.3 (sufficiency), p. 6: 'It is feasible because each chore has an eligible edge, and sufficiently large z covers the resulting finite loads'; Lemma 3.3 / eq. (2), p. 4: 'In particular, c_i(M) ≤ 1 and c_ih ≤ w∗ for every chore h and agent i'

import Mathlib

namespace ChoresWMMS

open Finset

theorem chores_have_eligible_edge {N M : Type} [Fintype N] [Nonempty N] [Fintype M] [DecidableEq N]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (B : N → M → N) (hB : ∀ i j, ∑ h ∈ univ.filter (fun h => B i h = j), c i h ≤ w j)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ i, (∀ j, w j ≤ w i) ∧ ∀ h, c i h ≤ ρ * w i := by sorry

end ChoresWMMS
