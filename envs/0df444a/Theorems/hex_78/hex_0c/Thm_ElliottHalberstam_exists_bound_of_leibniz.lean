-- Prove2me | Theorems.hex_78.hex_0c.Thm_ElliottHalberstam_exists_bound_of_leibniz
-- name    : ElliottHalberstam.exists_bound_of_leibniz
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:57:30.707183+00:00
-- url     : https://prove2.me/theorems/780c0037-ab72-59b9-8f65-7593e5da5163
-- title:
--   Solving the Leibniz identities
-- statement:
--   For every $k \in \mathbb{N}$ there is $c \ge 1$ such that: if $A, W : \mathbb{N} \to \mathbb{C}$, $P \ge 1 \ge \delta > 0$, $|W_0| \ge \delta$, $|W_j| \le P^{j+1}$ for $j \le k+1$, and $W_{m+1} = \sum_{i+j=m}\binom mi A_iW_j$ for $m \le k$, then
--   $$|A_k| \le c\,\Big(\frac{P^2}{\delta}\Big)^{k+1}.$$
--
--   _Role:_ the algebra that bounds $L$-series of $\Lambda\chi(\log)^k$ in terms of bounds for $L(s,\chi)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LogDerivBounds.lean#L73-L140

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.exists_bound_of_leibniz (k : ℕ) :
    ∃ c ≥ (1 : ℝ), ∀ (A W : ℕ → ℂ) (P δ : ℝ), 1 ≤ P → 0 < δ → δ ≤ 1 → δ ≤ ‖W 0‖ →
      (∀ j ≤ k + 1, ‖W j‖ ≤ P ^ (j + 1)) →
      (∀ m ≤ k, W (m + 1)
        = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ) * (A ij.1 * W ij.2)) →
      ‖A k‖ ≤ c * (P ^ 2 / δ) ^ (k + 1) := by sorry
