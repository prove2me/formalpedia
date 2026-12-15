-- Prove2me | Theorems.hex_9c.hex_8b.Thm_Noncomputability_Advances_schmidt_truncation
-- name    : Noncomputability.Advances.schmidt_truncation
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:21:04.899073+00:00
-- url     : https://prove2.me/theorems/9c8bc302-1259-5c35-9c19-8d5606bad30d
-- title:
--   The two attained maxima in the Schmidt truncation formula
-- statement:
--   Let $X$ be the complex coefficient matrix of a bipartite unit vector, so $\rho=XX^*$ is a density matrix. Write $\lambda_i$ for the eigenvalues of $\rho$, counted with multiplicity. For a positive integer $K$, the following maxima exist and share a positive value.
--
--   $$
--   \max_{|S|\le K}\ \sum_{i\in S}\lambda_i
--   =
--   \max_{\operatorname{rank}Y\le K,\ \operatorname{Tr}(YY^*)=1}
--   |\operatorname{Tr}(XY^*)|^2>0.
--   $$
--
--   Here $S$ ranges over eigenvalue indices and $Y$ over matrices of the same size as $X$. The formula includes the case in which the budget exceeds the number of eigenvalues.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section VIII, Schmidt truncation formula, lines 1931–1935 and 1956–1964.

import Definitions.hex_9f.hex_2f.Def_NCAnalytic
open Nonadditivity.Entropy
open scoped Matrix

theorem Noncomputability.Advances.schmidt_truncation {E B : Type} [Fintype E] [Fintype B] [DecidableEq E] (X : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (K : ℕ) (hK : 0 < K) :
    ∃ m : ℝ, 0 < m ∧
      IsGreatest {x : ℝ | ∃ s : Finset E, s.card ≤ K ∧ ∑ i ∈ s, ρ.weights i = x} m ∧
      IsGreatest {x : ℝ | ∃ Y : Matrix E B ℂ, Y.rank ≤ K ∧ (Y * Yᴴ).trace = 1 ∧
        Complex.normSq (X * Yᴴ).trace = x} m := by sorry
