-- Prove2me | Theorems.hex_5c.hex_92.Thm_RandAKR_lemma_9
-- name    : RandAKR.lemma_9
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:20:59.374479+00:00
-- url     : https://prove2.me/theorems/5c926984-3e9e-51b2-a43f-b32a52a2c527
-- title:
--   Lemma 9 — exactly one sign accepts both balanced graphs
-- statement:
--   Throughout, $f$ is a nontrivial increasing property of graphs on $n$ vertices, invariant under relabelling, $T=R_{1/3}(f)$ is its bounded-error randomized query complexity, $f^*(G)=1-f(\overline G)$ is its dual, and $d=\lceil\sqrt n\rceil$. The two *signs* are $f$ and $f^*$.
--
--   An *ordinary restriction* of order $N$ leaves free exactly the pairs inside a set $S$ of $N$ vertices, fixes every other pair, and is invariant under every permutation of $S$; so it is a graph property on $S$. On the dual sign the fixed pairs carry the complementary values. It is *nonconstant* if it takes both values.
--
--   For an ordinary restriction with $N$ free vertices put $\beta=\lfloor N/2\rfloor$, $U_\beta=K_\beta\sqcup K_{N-\beta}$, and let $B_\beta=\overline{U_\beta}$ be the complete bipartite graph between the two parts.
--
--   Fix $\alpha>0$. There are $\delta>0$ and $n_0$ such that, whenever $n\ge n_0$ and $T\le\delta n^{3/2}$, every nonconstant ordinary restriction with $N\ge\alpha n$ has
--   $$\text{one sign accepting both }U_\beta\text{ and }B_\beta,\qquad\text{and the opposite sign rejecting both.}$$
--
--   The accepting sign is called *strong* and the opposite sign *weak*. The strong sign determines on which side the next block of the chain in Section 5 is detached.
--
--   **Formalization Note** The paper's hypothesis $T=o(n^{3/2})$ and its $o(n)$ conclusions are stated with explicit constants: the threshold $\delta$ for $T\le\delta n^{3/2}$ and the threshold $n_0$ depend only on the linear-order fraction $\alpha$ and the tolerance $\varepsilon$ (where present), which is the uniformity declared at the start of Section 3. As in the paper, this is a step of a proof by contradiction: Theorem 1 implies that for small $\delta$ and large $n$ no such $f$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 6, Lemma 9, with the conventions of Sections 3 and 4

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph

namespace RandAKR
theorem lemma_9 (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
        α * n ≤ S.card → ρ.Nonconstant f →
        ∃ s : Bool, IsStrong f ρ S s ∧
          ∀ A ⊆ S, A.card = S.card / 2 →
            ¬ ρ.Accepts f (!s) (twoCliques A (S \ A)) ∧
              ¬ ρ.Accepts f (!s) (biclique A (S \ A)) := by sorry
end RandAKR
