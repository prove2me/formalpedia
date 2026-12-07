-- Prove2me | Theorems.hex_8e.hex_40.Thm_OptDQI_lemma_E_2
-- name    : OptDQI.lemma_E_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:56.525232+00:00
-- url     : https://prove2.me/theorems/8e408d85-7585-53bc-a2f8-ff6f4bf357de
-- title:
--   Lemma E.2 — $|R_k|=2^{2k-1}+2^{k-1}$, $|S_k|=2^{2k-1}-2^{k-1}$
-- statement:
--   For every positive integer $k$,
--
--   $$
--   |R_k|=2^{2k-1}+2^{k-1},\qquad |S_k|=2^{2k-1}-2^{k-1}.
--   $$
--
--   These counts give the case $d=2k$ of (97) and enter the base cases of the recursion.
--
--   **Formalization Note** The counts are stated in $\mathbb Z$ so that the difference is exact.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 51, Lemma E.2, eqs. (E2)-(E3)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Lemma E.2 (arXiv:2510.10967v2, p. 51). For every positive integer $k$:
$|R_k| = 2^{2k-1} + 2^{k-1}$ and $|S_k| = 2^{2k-1} - 2^{k-1}$. -/
theorem lemma_E_2 (k : ℕ) (hk : 1 ≤ k) :
    ((Rset k).ncard : ℤ) = 2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧
      ((Sset k).ncard : ℤ) = 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by sorry

end OptDQI
