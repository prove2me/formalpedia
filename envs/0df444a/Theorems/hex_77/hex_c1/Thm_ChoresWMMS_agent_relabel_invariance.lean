-- Prove2me | Theorems.hex_77.hex_c1.Thm_ChoresWMMS_agent_relabel_invariance
-- name    : ChoresWMMS.agent_relabel_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:45:03.074628+00:00
-- url     : https://prove2.me/theorems/77c1c987-1709-5aa2-ab0a-2b6f8c62903a
-- title:
--   Relabelling agents: $\mathrm{WMMS}_i(I^\sigma)=\mathrm{WMMS}_{\sigma(i)}(I)$ and $\alpha$-WMMS transfers
-- statement:
--   Definition 2 (p. 7) and Section 2.2 (p. 6) assume without loss of generality that the agents are indexed so that $w_1\ge w_2\ge\cdots\ge w_n$. This lemma justifies that convention: renaming the agents changes neither their WMMS values nor which allocations are $\alpha$-WMMS.
--
--   Let $I=(N,M,w,v)$ be an instance and $\sigma$ a permutation of the agent set $N$. Let $I^\sigma=(N,M,w\circ\sigma,v\circ\sigma)$ be the relabelled instance, in which agent $j$ has weight $w_{\sigma(j)}$ and cost function $v_{\sigma(j)}$. Then
--
--   1. $\mathrm{WMMS}_i(I^\sigma)=\mathrm{WMMS}_{\sigma(i)}(I)$ for every agent $i$; and
--   2. for every $\alpha$ and every allocation $A:M\to N$, $A$ is $\alpha$-WMMS in $I^\sigma$ if and only if $\sigma\circ A$ is $\alpha$-WMMS in $I$.
--
--   In particular, choosing $\sigma$ to sort the weights in non-increasing order loses nothing for the existence or computation of approximate WMMS allocations.
--
--   **Formalization Note** No positivity or sign assumptions are needed.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Definition 2 (Normalized Weights: w_1 >= w_2 >= ... >= w_n), p. 7; Section 2.2, p. 6; Definition 1, p. 6.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem agent_relabel_invariance {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (σ : N ≃ N) :
    (∀ i, WMMS (⟨fun j => I.w (σ j), fun j => I.v (σ j)⟩ : Instance N M) i
        = WMMS I (σ i)) ∧
      ∀ (α : ℝ) (A : M → N),
        IsApproxWMMS (⟨fun j => I.w (σ j), fun j => I.v (σ j)⟩ : Instance N M) α A ↔
          IsApproxWMMS I α (σ ∘ A) := by sorry

end ChoresWMMS
