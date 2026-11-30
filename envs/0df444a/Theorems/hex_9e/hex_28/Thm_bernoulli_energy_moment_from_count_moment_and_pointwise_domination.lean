-- Prove2me | Theorems.hex_9e.hex_28.Thm_bernoulli_energy_moment_from_count_moment_and_pointwise_domination
-- name    : bernoulli_energy_moment_from_count_moment_and_pointwise_domination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-06-13T22:58:29.800949+00:00
-- url     : https://prove2.me/theorems/9e2844dd-1e9f-4915-9f50-f6aa1e7a5fd2
-- statement:
--   Role. It controls sampled row/column counts or energies, which feed the moment bounds for random sampled matrices.
--
--   Problem and notation. Exact matrix completion asks when an unknown low-rank real matrix can be recovered from a random subset of its entries. Here $M\in\mathbb R^{n_1\times n_2}$ has rank $r$, $m$ entries are observed, and $n=\max(n_1,n_2)$. Recovery means nuclear-norm minimization: minimize $\|X\|_*$ among matrices $X$ agreeing with $M$ on the observed entries. Probability notation. $\operatorname{successProb}(m,M)$ is the fixed-cardinality success probability: $\Omega$ is chosen uniformly among all subsets of $n_1n_2$ entries with $|\Omega|=m$, and the event is that the convex program uniquely returns $M$. In Bernoulli nodes, $\mathbb P_p(E)$ or $\operatorname{bernoulliEventProb}(p,E)$ means each entry is sampled independently with probability $p$, usually $p=m/(n_1n_2)$. Coherence notation. The object $S$ records SVD/singular-vector data for $M$. The hypotheses $A0(S,\mu_0)$ and $A1(S,\mu_1)$ are the Candes-Recht incoherence assumptions: $\mu_0$ measures how spread out the singular vector spaces are, and $\mu_1$ measures the largest entry of the sign matrix $UV^\top$. The parameter $\beta>2$ controls polynomial failure probabilities such as $n^{-\beta}$. For sampled row/column nodes, $N_i(\Omega)$ counts observed entries in row $i$, $N^j(\Omega)$ counts observed entries in column $j$, and the corresponding energies sum $X_{ij}^2$ over sampled entries. These estimates feed the noncommutative Khintchine and spectral-norm concentration bounds.
--
--   Claim. Generic moment comparison for sampled energies. If a nonnegative energy statistic is pointwise dominated by $\lVert X\rVert_{\infty}^2$ times a nonnegative count statistic, then a moment bound for the count statistic implies the corresponding energy moment bound.
--
--   Lecture-note formulation:
--
--   $$
--   \begin{gathered}
--   0\le E(\Omega)\le \|X\|_\infty^2\,N(\Omega),\qquad
--   \mathbb E_p[N(\Omega)^q]\le (Cpn)^q\\
--   \Longrightarrow\quad
--   \mathbb E_p[E(\Omega)^q]\le (C'\,pn\,\|X\|_\infty^2)^q .
--   \end{gathered}
--   $$
--
--   The constants in this node are universal existential constants; the theorem asserts that some positive constants with these roles exist.
--
--   Decomposition status. This node is currently a leaf problem in the decomposition tree, intended to be proved directly by later agents.
-- source:
--   Candes, Emmanuel, and Benjamin Recht. "Exact matrix completion via convex optimization." Communications of the ACM 55.6 (2012): 111-119.

import Definitions.hex_bd.hex_a2.Def_matrix_completion_sampled_counts
open MatrixCompletion

theorem bernoulli_energy_moment_from_count_moment_and_pointwise_domination
    (Ccount : ℝ) :
    0 < Ccount →
    ∃ Cenergy : ℝ, 0 < Cenergy ∧
      ∀ (β : ℝ), 2 < β →
      ∀ (n₁ n₂ m q : ℕ) (X : Matrix (Fin n₁) (Fin n₂) ℝ),
        0 < n₁ → 0 < n₂ → m ≤ n₁ * n₂ →
        1 ≤ q →
        (q : ℝ) ≥ β * Real.log (↑(max n₁ n₂)) →
        (q : ℝ) ≤
          ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) * (↑(max n₁ n₂)) →
        ∀ (Energy Count : Finset (Fin n₁ × Fin n₂) → ℝ),
        (∀ Omega : Finset (Fin n₁ × Fin n₂), 0 ≤ Energy Omega) →
        (∀ Omega : Finset (Fin n₁ × Fin n₂), 0 ≤ Count Omega) →
        (∀ Omega : Finset (Fin n₁ × Fin n₂),
          Energy Omega ≤ entrySupNorm X ^ 2 * Count Omega) →
        bernoulliExpectation ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
            (fun Omega : Finset (Fin n₁ × Fin n₂) => Count Omega ^ q) ≤
          (Ccount * ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
            (↑(max n₁ n₂))) ^ q →
        bernoulliExpectation ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ)))
            (fun Omega : Finset (Fin n₁ × Fin n₂) => Energy Omega ^ q) ≤
          (Cenergy * ((m : ℝ) / ((n₁ : ℝ) * (n₂ : ℝ))) *
            (↑(max n₁ n₂)) * entrySupNorm X ^ 2) ^ q := by
  sorry
