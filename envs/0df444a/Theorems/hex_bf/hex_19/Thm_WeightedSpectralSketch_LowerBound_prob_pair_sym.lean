-- Prove2me | Theorems.hex_bf.hex_19.Thm_WeightedSpectralSketch_LowerBound_prob_pair_sym
-- name    : WeightedSpectralSketch.LowerBound.prob_pair_sym
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:26.533455+00:00
-- url     : https://prove2.me/theorems/bf19bae3-6cd2-5d1c-a669-ff31464414ac
-- title:
--   Two-slot symmetrization for uniform labelings
-- statement:
--   Let $X$ be a finite set of slots, $Y$ a finite set of vertices and $\sigma:X\to Y$ a uniformly random bijection. Fix a set of slots $S$ and two distinct slots $s_1,s_2\in S$. Let $Q_\sigma$ be a relation on vertices that depends on $\sigma$, and assume it is unchanged when $\sigma$ is precomposed with any permutation of $X$ that fixes every slot outside $S$. Then
--   $$\Pr_\sigma\big[Q_\sigma(\sigma(s_1),\sigma(s_2))\big]=\mathbb E_\sigma\left[\frac{\#\{(u,v):u\ne v\in\sigma(S),\ Q_\sigma(u,v)\}}{|S|(|S|-1)}\right].$$
--
--   In words: given everything outside $S$ and the vertex set $\sigma(S)$, the pair of vertices in the slots $s_1,s_2$ is a uniform ordered pair of distinct vertices of $\sigma(S)$. The source uses this to make the query edge $xy$ a uniform edge of a clique before applying Lemma 3.1.
--
--   **Formalization Note** Probabilities and expectations are the published uniform `prob` and `avg` over bijections `X ≃ Y`; ordered pairs of distinct vertices are `Finset.offDiag`.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, pp. 14–15 and 23, the conditioning steps in the proofs of Lemmas 5.3 and 6.2

import Mathlib
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat

namespace WeightedSpectralSketch.LowerBound

open Classical in
/-- Two-slot symmetrization (the conditioning step in the proofs of Lemmas 5.3 and 6.2, pp. 14–15,
23): let `σ : X ≃ Y` be a uniform labeling of slots by vertices, `S` a set of slots and `s₁ ≠ s₂`
two slots of `S`. If the predicate `Q σ` is unchanged when `σ` is precomposed with any permutation
of the slots supported in `S`, then the probability that `(σ s₁, σ s₂)` satisfies `Q σ` is the
average over `σ` of the fraction of ordered pairs of distinct vertices of `σ(S)` that satisfy
`Q σ`. -/
theorem prob_pair_sym {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (S : Finset X) (s₁ s₂ : X) (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (h₁₂ : s₁ ≠ s₂)
    (Q : (X ≃ Y) → Y → Y → Prop)
    (hQ : ∀ τ : Equiv.Perm X, (∀ x, x ∉ S → τ x = x) → ∀ σ : X ≃ Y, Q (τ.trans σ) = Q σ) :
    prob (fun σ : X ≃ Y => Q σ (σ s₁) (σ s₂)) =
      avg (fun σ : X ≃ Y =>
        (((S.map σ.toEmbedding).offDiag.filter (fun p => Q σ p.1 p.2)).card : ℝ) /
          (S.card * (S.card - 1) : ℕ)) := by sorry

end WeightedSpectralSketch.LowerBound
