-- Prove2me | Theorems.hex_75.hex_0e.Thm_ChoresWMMS_additive_assignment_rounding
-- name    : ChoresWMMS.additive_assignment_rounding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:05:19.189591+00:00
-- url     : https://prove2.me/theorems/750e3548-9619-52e9-a5a9-ae71e3d4a37a
-- title:
--   Additive assignment rounding: integral load at most $L_i+b_i$
-- statement:
--   This is the additive assignment rounding lemma (Shmoys–Tardos style), with an individual load budget and an individual edge-cost bound for every agent.
--
--   Let $N=\{1,\dots,m\}$ be agents and $M=\{1,\dots,n\}$ chores, and let $c_i(h)\ge 0$ be the cost of chore $h$ to agent $i$. Let $x=(x_{ih})$ be a fractional assignment covering each chore exactly once:
--   $$
--   x_{ih}\ge 0,\qquad \sum_{i\in N} x_{ih}=1\quad\text{for every } h\in M.
--   $$
--   Suppose that for each agent $i$ there are numbers $L_i$ and $b_i\ge 0$ such that
--
--   1. the fractional cost of agent $i$ is at most $L_i$: $\sum_{h\in M} c_i(h)\,x_{ih}\le L_i$;
--   2. every supported edge is cheap for its agent: $x_{ih}>0 \implies c_i(h)\le b_i$.
--
--   Then there is an integral assignment $\sigma:M\to N$ using only supported edges ($x_{\sigma(h)h}>0$ for every $h$) such that, simultaneously for all agents $i$,
--   $$
--   \sum_{h:\ \sigma(h)=i} c_i(h)\;\le\; L_i+b_i .
--   $$
--
--   In the source this lemma converts the fractional solution of the configuration-type LP into an allocation; it is applied with $L_i=\alpha(\rho,r)\,w_i$ and $b_i=\rho\,w_i$ to obtain the $(\alpha(\rho,r)+\rho)$-approximation for weighted maximin share.
--
--   **Formalization Note** Agents and chores are indexed by `Fin m` and `Fin n`; the cost matrix is `p`, the budgets are `L` and `bnd`. The polynomial running time asserted in the source is not part of this statement, which is the existence (combinatorial) content of the lemma.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Lemma 4.9 (Additive assignment rounding [23]), p. 10, with its proof (slots ordered by nonincreasing cost, bipartite matching integrality, charging of slot k ≥ 2 to slot k − 1); [23] = Shmoys–Tardos, An approximation algorithm for the generalized assignment problem (Math. Programming 62, 1993).

import Mathlib

namespace ChoresWMMS

theorem additive_assignment_rounding {m n : ℕ} (p : Fin m → Fin n → ℝ) (L bnd : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (y : Fin m → Fin n → ℝ) (hy0 : ∀ i j, 0 ≤ y i j)
    (hy1 : ∀ j, ∑ i, y i j = 1) (hload : ∀ i, ∑ j, p i j * y i j ≤ L i)
    (hb0 : ∀ i, 0 ≤ bnd i) (hb : ∀ i j, 0 < y i j → p i j ≤ bnd i) :
    ∃ σ : Fin n → Fin m, (∀ j, 0 < y (σ j) j) ∧
      ∀ i, ∑ j ∈ Finset.univ.filter (fun j => σ j = i), p i j ≤ L i + bnd i := by sorry

end ChoresWMMS
