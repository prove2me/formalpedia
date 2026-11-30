-- Prove2me | Theorems.hex_bc.hex_13.Thm_FoundationsML_MultiClass_branching_program_merge_index_bound
-- name    : FoundationsML.MultiClass.branching_program_merge_index_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:39:40.213869+00:00
-- url     : https://prove2.me/theorems/bc13f2ef-eb81-4974-8078-b81cc4c49762
-- title:
--   Merging into a $(\theta,\varepsilon)$-net: $I(T_{j+1})\le(1+\varepsilon)(1-\gamma)I(T_j)+\theta$ (Mansour–McAllester, Lemma 5)
-- statement:
--   This is Lemma 5 of Mansour and McAllester, *Boosting Using Branching Programs* (COLT 2000). Merging the children of one level of a branching program into the buckets of a $(\theta,\varepsilon)$-net increases the splitting index by at most a factor $1+\varepsilon$ and an additive $\theta$.
--
--   Let $I$ be an index function and $0=u_0<\dots<u_w=1$ a grid that is a $(\theta,\varepsilon)$-net: on each cell, $I(x)\le\max\bigl(\theta,(1+\varepsilon)I(q)\bigr)$ for all $x,q$ in the cell. One level of the algorithm splits every node $n_{k,j}$ of $T_j$ by a predicate $h$, which produces children $c=(k,b)$. Each child carries:
--   1. its fraction $\pi_c=\hat p_{k,j}\,\hat p^b_{k,j}$ of the sample, with $\sum_c\pi_c=1$;
--   2. its label frequency $q_c=\hat q(S^b_{k,j})$;
--   3. the index $\beta(c)\in\{1,\dots,w\}$ of a cell containing $q_c$.
--
--   The node $n_{i,j+1}$ of $T_{j+1}$ merges all children with $\beta(c)=i$. It receives the sample fraction $P_i=\sum_{\beta(c)=i}\pi_c$ and the label frequency
--   $$
--   Q_i=\frac{\sum_{\beta(c)=i}\pi_cq_c}{P_i},
--   $$
--   so that $I(T_{j+1})=\sum_iP_iI(Q_i)$. Suppose the splits reduce the index by a factor $1-\gamma$:
--   $$
--   \sum_c\pi_c\,I(q_c)\le(1-\gamma)\,I(T_j)
--   $$
--   (this is the $\gamma$-weak index reduction hypothesis, summed over the nodes of $T_j$). Then:
--   1. (bucket invariant) whenever $P_i>0$, $Q_i\in[u_{i-1},u_i]$;
--   2. $I(T_{j+1})=\displaystyle\sum_{i=1}^wP_i\,I(Q_i)\le(1+\varepsilon)(1-\gamma)\,I(T_j)+\theta$.
--
--   With $\varepsilon=\gamma/3$ and $\theta=\gamma I(T_j)/6$ this gives $I(T_{j+1})\le(1-\gamma/2)I(T_j)$ (Lemma 6 of the source). That geometric decrease drives the bound $I(T)\le e^{-\Omega(\gamma\sqrt{|T|})}$.
--
--   **Formalization Note** The children form an arbitrary finite type; $I(T_j)$ is a real parameter $J$. Values of $I$ at the children's frequencies are assumed nonnegative, as for any index function on $[0,1]$.
-- source:
--   Mansour and McAllester, Boosting Using Branching Programs, COLT 2000, pp. 220-224, https://www.learningtheory.org/colt2000/papers/MansourMcAllester2.pdf, Section 3, bucket invariant (p. 222) and Lemma 5 with proof (pp. 222-223)

import Mathlib

namespace FoundationsML.MultiClass

open Set Finset

theorem branching_program_merge_index_bound (I : ℝ → ℝ) (θ ε γ J : ℝ) (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (w : ℕ) (u : ℕ → ℝ)
    (hnet : ∀ i, 0 < i → i ≤ w → ∀ q ∈ Icc (u (i - 1)) (u i), ∀ x ∈ Icc (u (i - 1)) (u i),
      I x ≤ max θ ((1 + ε) * I q))
    {C : Type*} [Fintype C] (π q : C → ℝ) (hπ : ∀ c, 0 ≤ π c) (hπ1 : ∑ c, π c = 1)
    (hInn : ∀ c, 0 ≤ I (q c)) (β : C → ℕ) (hβ : ∀ c, 0 < β c ∧ β c ≤ w)
    (hqβ : ∀ c, q c ∈ Icc (u (β c - 1)) (u (β c)))
    (hsplit : ∑ c, π c * I (q c) ≤ (1 - γ) * J) :
    let P : ℕ → ℝ := fun i => ∑ c ∈ univ.filter (fun c => β c = i), π c
    let Q : ℕ → ℝ := fun i => (∑ c ∈ univ.filter (fun c => β c = i), π c * q c) / P i
    (∀ i, 0 < P i → Q i ∈ Icc (u (i - 1)) (u i)) ∧
    ∑ i ∈ Finset.Icc 1 w, P i * I (Q i) ≤ (1 + ε) * (1 - γ) * J + θ := by sorry

end FoundationsML.MultiClass
