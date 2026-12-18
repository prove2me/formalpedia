-- Prove2me | Theorems.hex_c2.hex_0c.Thm_FTInterfacesQLDPC_lemma_38
-- name    : FTInterfacesQLDPC.lemma_38
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:44.84758+00:00
-- url     : https://prove2.me/theorems/c20c076a-9a12-5efd-85d2-9d24aa255fc1
-- title:
--   Lemma 38 — recursive bound for the corruption probability of an antichain
-- statement:
--   Consider the failure process on the perfect binary tree of depth $z-1$ with $q_v\le\bar\delta^{2^{z-y}}$ for every node $v$ at depth $y$ and $0<\bar\delta\le\frac12$. Let $\bar T$ be a set of nodes satisfying eq. (151), $S$ any set of nodes, and $E=\{X_{v'}=0,\ v'\in S\}$.
--
--   1. If $|\bar T|>1$, fix $v=(i,j_1,\dots,j_y)\in\bar T$, let $a=v^{(-f(v))}$ with $f(v)$ as in eq. (154), and set $\bar T_0=\bar T\setminus\{v\}$ and $\bar T_1=\{v'\in\bar T\mid v'\notin\mathscr C(a)\}\cup\{a\}$. Then there is $0\le b_0<f(v)$ such that, with the extension $S'=S\cup\big(\tilde{\mathscr C}(v^{(-b_0)})\setminus\{v^{(-b_0)}\}\big)$ of $S$ by ancestors of $v$ and $E'=\{X_{v'}=0,\ v'\in S'\}$,
--   $$\Pr(X_{v'}\in\{1,2\}\ \forall v'\in\bar T\mid E)\le2\bar\delta^{2^{z-y}}\Pr(X_{v'}\in\{1,2\}\ \forall v'\in\bar T_0\mid E')+\Pr(X_{v'}\in\{1,2\}\ \forall v'\in\bar T_1\mid E)\qquad(157).$$
--   2. If $\bar T=\{v\}$ with $v$ at depth $y$, then $\Pr(X_v\in\{1,2\}\mid E)\le2\bar\delta^{2^{z-y}}$ (eq. (158)).
--
--   Applied recursively, this reduces the corruption probability of a set of output blocks to products of single-node failure probabilities (Lemma 41).
--
--   **Formalization Note** Conditional probabilities given an event of probability zero are $0$.
--
--   Differences from the source:
--   - reading: S' ⊇ S a specific extension of S, defined using the ancestors of the fixed node v → ∃ b₀ < f(v) with S' = S ∪ (C̃(v^{(−b₀)}) ∖ {v^{(−b₀)}}); reason: the proof (eqs. (164)-(165)) defines S' this way with b₀ maximizing the conditional probability
--   - generalization: Pr(X_v = 1 | X_{v^{(−1)}} = 0) = τ_{r−y} ≤ δ̄^{2^{z−y}}, one value per depth → independent failure probabilities q_v per node with q_v ≤ δ̄^{2^{z−y}}; reason: the per-depth model is the case q_v = τ_{r−y}; the proof uses only the upper bound and independence
--   - encoding: Pr(· | E) for an event E → Pr(· ∩ E)/Pr(E), equal to 0 when Pr(E) = 0; reason: the paper does not treat null events; with this convention the bounds stay meaningful
-- source:
--   arXiv:2602.16948v2, Lemma 38, p. 56

import Mathlib
import Definitions.hex_41.hex_a4.Def_FTInterfacesQLDPC_FailureTree

namespace FTInterfacesQLDPC

open Classical in
/-- Lemma 38 (arXiv:2602.16948v2, p. 56). On the perfect binary tree of depth `z - 1` with
independent node failures of probabilities `q v ≤ δ̄^{2^{z-y}}` (`0 < δ̄ ≤ 1/2`), let `T` be a set of
nodes satisfying eq. (151) and `S` any set of nodes, `E = {X_{v'} = 0, v' ∈ S}`.
1. If `|T| > 1`, for every `v ∈ T` at depth `y`, with `a = v^{(-f(v))}`, `T₀ = T ∖ {v}` and
   `T₁ = {v' ∈ T | v' ∉ C(a)} ∪ {a}`, there is `0 ≤ b₀ < f(v)` such that, with the extension
   `S' = S ∪ (C̃(v^{(-b₀)}) ∖ {v^{(-b₀)}})` of `S` by ancestors of `v` and `E' = {X_{v'} = 0, v' ∈ S'}`,
   `Pr(X_{v'} ∈ {1,2} ∀ v' ∈ T | E) ≤ 2 δ̄^{2^{z-y}} Pr(X_{v'} ∈ {1,2} ∀ v' ∈ T₀ | E')
   + Pr(X_{v'} ∈ {1,2} ∀ v' ∈ T₁ | E)` (eq. (157)).
2. If `|T| = 1`, `T = {v}`, then `Pr(X_v ∈ {1,2} | E) ≤ 2 δ̄^{2^{z-y}}` (eq. (158)).
Conditional probabilities given an event of probability zero are `0`. -/
theorem lemma_38 (z : ℕ) (q : Node z → ℝ) (δbar : ℝ) (hq : TreeHyp q δbar)
    (T : Finset (Node z)) (hT : IsTreeAntichain T) (S : Finset (Node z)) :
    (1 < T.card → ∀ v ∈ T, ∃ b₀ : ℕ, b₀ < fIndex T v ∧
      treeCondPr q (AllCorrupted T) (AllZero S) ≤
        2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) *
          treeCondPr q (AllCorrupted (T.erase v))
            (AllZero (S ∪ Finset.univ.filter fun u =>
              Node.StrictAnc u (Node.anc b₀ v))) +
        treeCondPr q
          (AllCorrupted ((T.filter fun v' => ¬ Node.AncOrSelf (Node.anc (fIndex T v) v) v') ∪
            {Node.anc (fIndex T v) v}))
          (AllZero S)) ∧
    (T.card = 1 → ∀ v ∈ T,
      treeCondPr q (AllCorrupted {v}) (AllZero S) ≤ 2 * δbar ^ (2 ^ (z - (v.1 : ℕ)))) := by sorry

end FTInterfacesQLDPC
