-- Prove2me | Theorems.hex_c4.hex_74.Thm_quadratic_neumann_correction_from_index_partition_bounds
-- name    : quadratic_neumann_correction_from_index_partition_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-06-14T00:08:05.142767+00:00
-- url     : https://prove2.me/theorems/c474b58f-d8d2-4059-b203-8ccde5671513
-- statement:
--   Role. It belongs to the golfing/Neumann-series certificate branch, where the certificate is decomposed into linear and quadratic sampling terms.
--
--   Problem and notation. Exact matrix completion asks when an unknown low-rank real matrix can be recovered from a random subset of its entries. Here $M\in\mathbb R^{n_1\times n_2}$ has rank $r$, $m$ entries are observed, and $n=\max(n_1,n_2)$. Recovery means nuclear-norm minimization: minimize $\|X\|_*$ among matrices $X$ agreeing with $M$ on the observed entries. Probability notation. $\operatorname{successProb}(m,M)$ is the fixed-cardinality success probability: $\Omega$ is chosen uniformly among all subsets of $n_1n_2$ entries with $|\Omega|=m$, and the event is that the convex program uniquely returns $M$. In Bernoulli nodes, $\mathbb P_p(E)$ or $\operatorname{bernoulliEventProb}(p,E)$ means each entry is sampled independently with probability $p$, usually $p=m/(n_1n_2)$. Coherence notation. The object $S$ records SVD/singular-vector data for $M$. The hypotheses $A0(S,\mu_0)$ and $A1(S,\mu_1)$ are the Candes-Recht incoherence assumptions: $\mu_0$ measures how spread out the singular vector spaces are, and $\mu_1$ measures the largest entry of the sign matrix $UV^\top$. The parameter $\beta>2$ controls polynomial failure probabilities such as $n^{-\beta}$. For certificate nodes, $T$ is the tangent space at $M$, $P_T$ and $P_{T^\perp}$ are the tangent and normal projections, and $P_\Omega$ keeps only observed entries. The Neumann-series estimates control the dual certificate used to prove uniqueness of nuclear-norm recovery.
--
--   Claim. Combine the five index-partition estimates for the quadratic Neumann correction. The proof expands (6.20), applies the spectral-norm triangle inequality, and uses a finite union bound over the five high-probability events.
--
--   Lecture-note formulation:
--
--   $$
--   \text{bounds for the relevant centered and mean pieces}
--   \quad\Longrightarrow\quad
--   \|Q\|\le \text{the stated Neumann-term bound}.
--   $$
--
--   Decomposition status. A corresponding proof sketch reduces this node to smaller mathematical subclaims. The checked reduction uses 3 subclaims: quadratic Neumann correction bound from index partition bounds; Bernoulli five event intersection probability from lower bounds; Bernoulli event probability mono.
-- source:
--   Candes, Emmanuel, and Benjamin Recht. "Exact matrix completion via convex optimization." Communications of the ACM 55.6 (2012): 111-119.

import Definitions.hex_a8.hex_5b.Def_matrix_completion_neumann
open MatrixCompletion

theorem quadratic_neumann_correction_from_index_partition_bounds
    {n₁ n₂ r : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} (S : SVD M r)
    (p C0 C123 C132 C112 Call c0 c123 c132 c112 call β lam : ℝ) :
    0 ≤ p → p ≤ 1 →
    0 < c0 → 0 < c123 → 0 < c132 → 0 < c112 → 0 < call →
    bernoulliEventProb p
        (fun Omega => spectralNorm (quadraticNeumannAllEqualContribution Omega S p) ≤
          C0 * Real.rpow lam (-((3 : ℝ) / 2))) ≥
        1 - c0 * Real.rpow (↑(max n₁ n₂)) (-β) →
    bernoulliEventProb p
        (fun Omega => spectralNorm (quadraticNeumannFirstIndexDistinctContribution Omega S p) ≤
          C123 * Real.rpow lam (-((3 : ℝ) / 2))) ≥
        1 - c123 * Real.rpow (↑(max n₁ n₂)) (-β) →
    bernoulliEventProb p
        (fun Omega => spectralNorm (quadraticNeumannMiddleIndexDistinctContribution Omega S p) ≤
          C132 * Real.rpow lam (-((3 : ℝ) / 2))) ≥
        1 - c132 * Real.rpow (↑(max n₁ n₂)) (-β) →
    bernoulliEventProb p
        (fun Omega => spectralNorm (quadraticNeumannLastIndexDistinctContribution Omega S p) ≤
          C112 * Real.rpow lam (-((3 : ℝ) / 2))) ≥
        1 - c112 * Real.rpow (↑(max n₁ n₂)) (-β) →
    bernoulliEventProb p
        (fun Omega => spectralNorm (quadraticNeumannAllDistinctContribution Omega S p) ≤
          Call * Real.rpow lam (-((3 : ℝ) / 2))) ≥
        1 - call * Real.rpow (↑(max n₁ n₂)) (-β) →
    bernoulliEventProb p
        (fun Omega =>
          NeumannCertificateTermSpectralBound Omega S p 2
            (((((C0 + C123) + C132) + C112) + Call) *
              Real.rpow lam (-((3 : ℝ) / 2)))) ≥
        1 - (((((c0 + c123) + c132) + c112) + call) *
          Real.rpow (↑(max n₁ n₂)) (-β)) := by
  sorry
