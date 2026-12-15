-- Prove2me | Theorems.hex_cb.hex_b6.Thm_Noncomputability_Advances_schmidt_upper
-- name    : Noncomputability.Advances.schmidt_upper
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:12:54.418217+00:00
-- url     : https://prove2.me/theorems/cbb66929-35c8-5524-ad22-c1e983ae31eb
-- title:
--   An upper bound on overlap with a matrix of bounded rank
-- statement:
--   Let $X$ be the complex coefficient matrix of a bipartite unit vector, so $\rho=XX^*$ is a density matrix. Write $\lambda_i$ for the eigenvalues of $\rho$, counted with multiplicity. Let $Y$ be a matrix of the same size with rank at most $K$, where $K$ is any nonnegative integer.
--
--   There is a subset $S$ of eigenvalue indices with $|S|\le K$ such that
--
--   $$
--   |\operatorname{Tr}(XY^*)|^2
--   \le \left(\sum_{i\in S}\lambda_i\right)\operatorname{Tr}(YY^*).
--   $$
--
--   This bounds the overlap with any trial vector of bounded Schmidt rank, including vectors of arbitrary norm.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Schmidt truncation formula, lines 1931–1935 and 1956–1964.

import Definitions.hex_9f.hex_2f.Def_NCAnalytic
open Nonadditivity.Entropy
open scoped Matrix

theorem Noncomputability.Advances.schmidt_upper {E B : Type} [Fintype E] [Fintype B] [DecidableEq E] (X Y : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (K : ℕ) (hY : Y.rank ≤ K) :
    ∃ s : Finset E, s.card ≤ K ∧
      Complex.normSq (X * Yᴴ).trace ≤ (∑ i ∈ s, ρ.weights i) * (Y * Yᴴ).trace.re := by sorry
