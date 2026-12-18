-- Prove2me | Theorems.hex_ba.hex_b1.Thm_LocalDecodersFT_theorem_3_10
-- name    : LocalDecodersFT.theorem_3_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:37.778963+00:00
-- url     : https://prove2.me/theorems/bab15fdb-f707-535e-9e9d-a4f005c871ce
-- title:
--   Theorem 3.10 — hierarchical cluster decoupling
-- statement:
--   Assume the standing assumptions of Section 3.2. These are: a cellular-automaton decoder on the finite torus $\mathbb Z_L^D$ satisfying linear defect, message and cluster erosion and cluster decoupling with constants $a,b,\lambda,\mu\ge1$, and sparsity parameters $(\beta,\gamma,n)$ satisfying (2.2) with $b_k\ge(1+\mu)w_k$ for every $k$ and $w_0\ge1$. Let $N=\bigsqcup_{k,i}C^{(i)}_k$ be the decomposition of a noise realization into its $k$-clusters. Let $\zeta$ be the trajectory started from $N$ and $\zeta^{(i)}_k$ the trajectory started from $C^{(i)}_k$. Then
--   $$\Delta\zeta=\sum_{k,i}\Delta\zeta^{(i)}_k\quad\text{in }\mathbb F_2^{\Lambda_e}.$$
--
--   The decoder's net correction is therefore the sum of the corrections it makes on each cluster separately.
--
--   **Formalization Note (standing assumption)** As in the paper (Section 3.2, p. 25), the erosion properties are assumed for every initial configuration on the finite torus. The paper calls this a simplification, since on a finite system they can fail for clusters large enough to cause a logical error, so a concrete decoder may not satisfy these hypotheses on small tori.
--
--   **Formalization Note** The double sum is written as: whenever $N_K=\emptyset$, $\Delta\zeta=\sum_{k<K}\sum_{C}\Delta\zeta_C$ over the $k$-clusters $C$. Because $N$ is finite, $N_K=\emptyset$ for large $K$.
--
--   Differences from the source:
--   - encoding: Δζ = Σ_{k,i} Δζ_k^{(i)} over the decomposition of N → for every K with N_K = ∅, Δζ = Σ_{k<K} Σ_{C ∈ k-clusters} Δζ_C; reason: N is finite, so N_K = ∅ for large K and no k-cluster exists at levels k ≥ K; the two sums agree
--   - reading: "cellular-automaton decoder" (assumptions of Section 2.1) → IsCADecoder: the rule depends only on a neighbourhood containing the site, the clock increments, defect-gated flips and syndrome consistency along trajectories, message output and flips independent of correction channels, trivial messages stay trivial; reason: these are the Section 2.1 axioms; the site belonging to its own neighbourhood is what makes "trivial messages remain trivial" and the clock rule meaningful
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 3.10, p. 25

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

namespace LocalDecodersFT

/-- Theorem 3.10 (hierarchical cluster decoupling; arXiv:2609.11457v2, p. 25). Under the
standing assumptions of Section 3.2 — a CA decoder on the finite torus `ℤ_L^D` satisfying linear
defect erosion, linear message erosion, linear cluster erosion and cluster decoupling with
constants `a, b, λ, μ ≥ 1`, and sparsity parameters `(β, γ, n)` satisfying (2.2) with
`b_k ≥ (1 + μ) w_k` for all `k` and `w₀ ≥ 1` — the net correction of the trajectory with initial
errors `N` is the sum of the net corrections of the trajectories started from the individual
`k`-clusters of `N`: if `N_K = ∅` then `Δζ = ∑_{k < K} ∑_{C a k-cluster} Δζ_C`. -/
theorem theorem_3_10 {D ne nm q L : ℕ} [NeZero L] (A : CARule D ne nm q)
    (hA : IsCADecoder A L) (a b lam mu : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlam : 1 ≤ lam)
    (hmu : 1 ≤ mu) (hdef : A.DefectErosionWith L a) (hmsg : A.MessageErosionWith L b)
    (hcl : A.ClusterErosionWith L lam) (hdec : A.ClusterDecouplingWith L mu)
    (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (N : Finset (Qb D L ne)) (K : ℕ) (hK : levelSet qdist β γ n N K = ∅) :
    A.netCorr L (indicator N) =
      ∑ k ∈ Finset.range K, ∑ C ∈ kClusters qdist β γ n N k, A.netCorr L (indicator C) := by sorry

end LocalDecodersFT
