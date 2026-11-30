-- Prove2me | Theorems.hex_62.hex_c7.Thm_normal_certificate_inner_lt_nuclear_norm_of_nonzero_normal_component
-- name    : normal_certificate_inner_lt_nuclear_norm_of_nonzero_normal_component
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-06-14T00:25:37.945077+00:00
-- url     : https://prove2.me/theorems/62c75615-485f-4642-a8f6-7b2e13e5dbc7
-- statement:
--   Role. It is part of the deterministic convex-optimization argument linking injectivity and dual certificates to exact recovery.
--
--   Problem and notation. Exact matrix completion asks when an unknown low-rank real matrix can be recovered from a random subset of its entries. Here $M\in\mathbb R^{n_1\times n_2}$ has rank $r$, $m$ entries are observed, and $n=\max(n_1,n_2)$. Recovery means nuclear-norm minimization: minimize $\|X\|_*$ among matrices $X$ agreeing with $M$ on the observed entries. Probability notation. $\operatorname{successProb}(m,M)$ is the fixed-cardinality success probability: $\Omega$ is chosen uniformly among all subsets of $n_1n_2$ entries with $|\Omega|=m$, and the event is that the convex program uniquely returns $M$. In Bernoulli nodes, $\mathbb P_p(E)$ or $\operatorname{bernoulliEventProb}(p,E)$ means each entry is sampled independently with probability $p$, usually $p=m/(n_1n_2)$. Coherence notation. The object $S$ records SVD/singular-vector data for $M$. The hypotheses $A0(S,\mu_0)$ and $A1(S,\mu_1)$ are the Candes-Recht incoherence assumptions: $\mu_0$ measures how spread out the singular vector spaces are, and $\mu_1$ measures the largest entry of the sign matrix $UV^\top$. The parameter $\beta>2$ controls polynomial failure probabilities such as $n^{-\beta}$. For certificate nodes, $T$ is the tangent space at $M$, $P_T$ and $P_{T^\perp}$ are the tangent and normal projections, and $P_\Omega$ keeps only observed entries. The Neumann-series estimates control the dual certificate used to prove uniqueness of nuclear-norm recovery.
--
--   Claim. Nuclear/spectral duality in strict form: a normal certificate with spectral norm < 1 pairs strictly below the nuclear norm of every nonzero normal component.
--
--   Lecture-note formulation:
--
--   $$
--   \langle Y,H\rangle
--   \le \langle UV^\top,P_T H\rangle+\left\|P_{T^\perp}H\right\|_\*
--   \quad\text{with strict inequality for every nonzero feasible }H.
--   $$
--
--   Decomposition status. This node is currently a leaf problem in the decomposition tree, intended to be proved directly by later agents.
-- source:
--   Candes, Emmanuel, and Benjamin Recht. "Exact matrix completion via convex optimization." Communications of the ACM 55.6 (2012): 111-119.

import Definitions.hex_8d.hex_07.Def_matrix_completion_tangent
open MatrixCompletion

theorem normal_certificate_inner_lt_nuclear_norm_of_nonzero_normal_component
    {n₁ n₂ r : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    (S : SVD M r) (Y H : Matrix (Fin n₁) (Fin n₂) ℝ) :
    spectralNorm (normalProjection S Y) < 1 →
    normalProjection S H ≠ 0 →
    matrixInner (normalProjection S Y) (normalProjection S H) <
      nuclearNorm (normalProjection S H) := by
  sorry
