-- Prove2me | Theorems.hex_77.hex_3c.Thm_neumann_certificate_remainder_bound_from_scaled_tangent_concentration
-- name    : neumann_certificate_remainder_bound_from_scaled_tangent_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-06-14T00:05:38.619153+00:00
-- url     : https://prove2.me/theorems/773c943c-5898-48c0-9e3e-4c109f158065
-- statement:
--   Role. It belongs to the golfing/Neumann-series certificate branch, where the certificate is decomposed into linear and quadratic sampling terms.
--
--   Problem and notation. Exact matrix completion asks when an unknown low-rank real matrix can be recovered from a random subset of its entries. Here $M\in\mathbb R^{n_1\times n_2}$ has rank $r$, $m$ entries are observed, and $n=\max(n_1,n_2)$. Recovery means nuclear-norm minimization: minimize $\|X\|_*$ among matrices $X$ agreeing with $M$ on the observed entries. Probability notation. $\operatorname{successProb}(m,M)$ is the fixed-cardinality success probability: $\Omega$ is chosen uniformly among all subsets of $n_1n_2$ entries with $|\Omega|=m$, and the event is that the convex program uniquely returns $M$. In Bernoulli nodes, $\mathbb P_p(E)$ or $\operatorname{bernoulliEventProb}(p,E)$ means each entry is sampled independently with probability $p$, usually $p=m/(n_1n_2)$. Coherence notation. The object $S$ records SVD/singular-vector data for $M$. The hypotheses $A0(S,\mu_0)$ and $A1(S,\mu_1)$ are the Candes-Recht incoherence assumptions: $\mu_0$ measures how spread out the singular vector spaces are, and $\mu_1$ measures the largest entry of the sign matrix $UV^\top$. The parameter $\beta>2$ controls polynomial failure probabilities such as $n^{-\beta}$. For certificate nodes, $T$ is the tangent space at $M$, $P_T$ and $P_{T^\perp}$ are the tangent and normal projections, and $P_\Omega$ keeps only observed entries. The Neumann-series estimates control the dual certificate used to prove uniqueness of nuclear-norm recovery. For tangent-space nodes, the main event is that the sampled tangent operator is well conditioned; this prevents a nonzero tangent perturbation from agreeing with M on the sampled entries.
--
--   Claim. Deterministic Lemma 4.8 reduction: formula-scale tangent concentration controls the whole Neumann certificate tail from $k = 3$, after the scale is known to be at most 1/2.
--
--   Lecture-note formulation:
--
--   $$
--   \left\|P_T-p^{-1}P_TP_\Omega P_T\right\|_{T\to T}\le \frac12
--   \quad\Longrightarrow\quad
--   \left\|\sum_{k\ge3}(P_T-p^{-1}P_TP_\Omega P_T)^k(UV^\top)\right\|
--   \le \text{geometric-series bound}.
--   $$
--
--   The constants in this node are universal existential constants; the theorem asserts that some positive constants with these roles exist.
--
--   Decomposition status. A corresponding proof sketch reduces this node to smaller mathematical subclaims. The checked reduction uses 4 subclaims: tangent sampling concentration implies Neumann error operator contraction; tangent sampling concentration implies sampled tangent operator Frobenius bound; sign matrix Frobenius norm le sqrt rank; Neumann scaled contraction and sampled Frobenius imply remainder formula bound.
-- source:
--   Candes, Emmanuel, and Benjamin Recht. "Exact matrix completion via convex optimization." Communications of the ACM 55.6 (2012): 111-119.

import Definitions.hex_a8.hex_5b.Def_matrix_completion_neumann
open MatrixCompletion

theorem neumann_certificate_remainder_bound_from_scaled_tangent_concentration
    (Cdev : ℝ) :
    ∃ Ctail : ℝ, 0 < Ctail ∧
      ∀ (β : ℝ), 2 < β →
      ∀ (n₁ n₂ r m : ℕ) (M : Matrix (Fin n₁) (Fin n₂) ℝ)
        (μ₀ μ₁ : ℝ) (S : SVD M r)
        (Omega : Finset (Fin n₁ × Fin n₂)),
        0 < n₁ → 0 < n₂ → 0 < r → m ≤ n₁ * n₂ →
        1 ≤ μ₀ → 1 ≤ μ₁ →
        A0 S μ₀ → A1 S μ₁ →
        tangentSamplingDeviationScale Cdev β μ₀ (max n₁ n₂) r m ≤ (1 : ℝ) / 2 →
        TangentSamplingConcentration Omega S
          ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
          (tangentSamplingDeviationScale Cdev β μ₀ (max n₁ n₂) r m) →
        NeumannCertificateTailSpectralBound Omega S
          ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) 3
          (neumannRemainderFormulaBound Ctail β μ₀ (max n₁ n₂) r m) := by
  sorry
