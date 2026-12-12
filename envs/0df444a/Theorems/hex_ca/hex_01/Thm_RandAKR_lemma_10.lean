-- Prove2me | Theorems.hex_ca.hex_01.Thm_RandAKR_lemma_10
-- name    : RandAKR.lemma_10
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:21:21.22336+00:00
-- url     : https://prove2.me/theorems/ca017974-ac93-559a-8e92-8bb21f42898d
-- title:
--   Lemma 10 — distance two on the weak sign
-- statement:
--   Throughout, $f$ is a nontrivial increasing property of graphs on $n$ vertices, invariant under relabelling, $T=R_{1/3}(f)$ is its bounded-error randomized query complexity, $f^*(G)=1-f(\overline G)$ is its dual, and $d=\lceil\sqrt n\rceil$. The two *signs* are $f$ and $f^*$.
--
--   An *ordinary restriction* of order $N$ leaves free exactly the pairs inside a set $S$ of $N$ vertices, fixes every other pair, and is invariant under every permutation of $S$; so it is a graph property on $S$. On the dual sign the fixed pairs carry the complementary values. It is *nonconstant* if it takes both values.
--
--   For an ordinary restriction with free vertex set $S$, $|S|=N$, put $\beta=\lfloor N/2\rfloor$. The *strong* sign accepts both $K_\beta\sqcup K_{N-\beta}$ and its complement; the opposite sign is *weak*. For a graph $P$ and a vertex set $X$, $N_P[X]$ is $X$ together with its neighbours in $P$.
--
--   Fix $\alpha,\varepsilon>0$. There are $\delta>0$ and $n_0$ such that, whenever $n\ge n_0$, $T\le\delta n^{3/2}$, $N\ge\alpha n$ and the restriction is nonconstant, the following hold.
--
--   1. If the weak sign accepts $P$, $P$ has at most $3T$ edges, $X\subseteq S$ has $d$ vertices and $|N_P[X]|\le\beta$, then
--   $$\#\{v\in S:\ v\text{ is at distance more than }2\text{ from }X\text{ in }P\}\le\varepsilon n .$$
--   2. The weak sign rejects $K_s\sqcup K_{N-s}$ for every $s$ with $d\le s\le\beta$.
--
--   The second part identifies the strong sign in reordered restrictions; the first forces many edges through a deferred block.
--
--   **Formalization Note** The paper's hypothesis $T=o(n^{3/2})$ and its $o(n)$ conclusions are stated with explicit constants: the threshold $\delta$ for $T\le\delta n^{3/2}$ and the threshold $n_0$ depend only on the linear-order fraction $\alpha$ and the tolerance $\varepsilon$ (where present), which is the uniformity declared at the start of Section 3. As in the paper, this is a step of a proof by contradiction: Theorem 1 implies that for small $\delta$ and large $n$ no such $f$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 7, Lemma 10, with the conventions of Sections 3 and 4

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph

namespace RandAKR
theorem lemma_10 (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
        α * n ≤ S.card → ρ.Nonconstant f →
        ∀ s : Bool, IsStrong f ρ S s →
          (∀ P, ρ.Accepts f (!s) P → P.edgeSet.ncard ≤ 3 * graphR f →
            ∀ X ⊆ S, X.card = cutoff n → (closedNbhd P X).ncard ≤ S.card / 2 →
              ({v | v ∈ S ∧ v ∉ closedNbhd P (closedNbhd P X)}.ncard : ℝ) ≤ ε * n) ∧
          ∀ A ⊆ S, cutoff n ≤ A.card → A.card ≤ S.card / 2 →
            ¬ ρ.Accepts f (!s) (twoCliques A (S \ A)) := by sorry
end RandAKR
