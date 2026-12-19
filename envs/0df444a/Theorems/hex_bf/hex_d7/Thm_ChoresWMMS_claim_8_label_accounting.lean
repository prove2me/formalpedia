-- Prove2me | Theorems.hex_bf.hex_d7.Thm_ChoresWMMS_claim_8_label_accounting
-- name    : ChoresWMMS.claim_8_label_accounting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:20:06.543991+00:00
-- url     : https://prove2.me/theorems/bfd7e67e-9ad7-580f-98be-c8110b76cc45
-- title:
--   Claim 8 accounting: $Z^2_j\ge0$, $\kappa$-cost $\le\sum Y_j$, total $-\sum Y_j<3\sum W_s$
-- statement:
--   This is the accounting that closes the proof of Claim 8 (Appendix B.2, p. 31), stated as three inequalities between real numbers.
--
--   In the proof, every item of $[1,L_{r_{i+1}}]$ carries one of the labels $\gamma$, $\lambda$ or $\kappa$. For $1\le j\le i-1$:
--
--   - $Z^1_j=(L_{r_{j+1}}-d_{r_{j+1}})\,w_{r_{j+1}}$ is the total cost of $S^1_{j+1,\kappa}$;
--   - $Z^2_j=|S^{2,+}_{j,\kappa}|\,w_{r_{j+1}}-\sum_{e\in S^{2,+}_{j,\kappa}}v(e)$ is the increase obtained by raising the cost of each item of $S^{2,+}_{j,\kappa}$ to $w_{r_{j+1}}$;
--   - $Y_j\ge Z^1_j+Z^2_j$ by inequality (2).
--
--   The theorem states:
--
--   1. **$Z^2_j$ is nonnegative.** If every item $e$ of a finite set $S$ has cost $c(e)\le w$, then
--   $$|S|\cdot w-\sum_{e\in S}c(e)\ \ge\ 0 .$$
--   2. **The $\kappa$ items are paid for by the $Y_j$.** Suppose the items of $\bigcup_j S^1_{j,\kappa}$ cost $K_1=\sum_{j=1}^{i-1}Z^1_j$, the items of $S^2_\kappa$ cost $K_2\le\sum_{j=1}^{i-1}Z^2_j$, and $Z^1_j+Z^2_j\le Y_j$ for each $j$. Then
--   $$K_1+K_2\le\sum_{j=1}^{i-1}Y_j .$$
--   3. **Combining the three labels.** Let $R=r_{i+1}-1\ge1$, let $W_1,\dots,W_R\ge0$ be the group totals, and let $G$, $\Lambda$, $K$ be the total costs of the $\gamma$-, $\lambda$- and $\kappa$-labelled items. Suppose
--   $$G\le W_1+\dots+W_R,\qquad \Lambda<W_1+2W_2+\dots+2W_R,\qquad K\le Y,$$
--   where $Y=\sum_{j\in[i-1]}Y_j$. Then
--   $$G+\Lambda+K-Y\;<\;3W_1+\dots+3W_R .$$
--
--   Item 3 is the final display of the proof, $\sum_{j}v^\star_{r_j}(\cdot)^{w_{r_{i+1}}}+v^\star_{r_i}(\cdot)^{w_{r_{i+1}}}-\sum_j Y_j<3W_1+\dots+3W_{r_{i+1}-1}$, once the left-hand capped cost is split by label.
--
--   **Formalization Note** Item sets are finite sets of natural numbers. The three parts are universally quantified and independent; they isolate the arithmetic of the paragraph from the combinatorial labelling.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix B.2 (Proof of Claim 8), p. 31: 'let Z2_j be the nonnegative increase obtained by replacing each cost in S2,+_{j,kappa} by w_{r_{j+1}} ... By inequality 2, we have Y_j >= Z1_j + Z2_j ... The total cost of S2_kappa can be covered by Z2_1 + ... + Z2_{i-1}. Therefore, the total cost of S_kappa is no larger than sum_{j in [i-1]} Y_j. Each item in [1, L_{r_{i+1}}] is labeled with gamma, lambda or kappa. Using the bounds for the three labels, we obtain ... < 3W_1 + ... + 3W_{r_{i+1}-1}.' (gamma bound W_1+...+W_{r_{i+1}-1}, lambda bound W_1 + 2W_2 + ... + 2W_{r_{i+1}-1}, p. 30-31)

import Mathlib

namespace ChoresWMMS

open Finset

theorem claim_8_label_accounting :
    (∀ (S : Finset ℕ) (c : ℕ → ℝ) (w : ℝ), (∀ e ∈ S, c e ≤ w) →
      0 ≤ (S.card : ℝ) * w - ∑ e ∈ S, c e) ∧
    (∀ (i : ℕ) (Z₁ Z₂ Y : ℕ → ℝ) (K₁ K₂ : ℝ), K₁ = ∑ j ∈ Ico 1 i, Z₁ j →
      K₂ ≤ ∑ j ∈ Ico 1 i, Z₂ j → (∀ j ∈ Ico 1 i, Z₁ j + Z₂ j ≤ Y j) →
      K₁ + K₂ ≤ ∑ j ∈ Ico 1 i, Y j) ∧
    (∀ (R : ℕ) (W : ℕ → ℝ) (G Λ K Ysum : ℝ), 1 ≤ R → (∀ s, 0 ≤ W s) →
      G ≤ ∑ s ∈ Icc 1 R, W s → Λ < W 1 + ∑ s ∈ Icc 2 R, 2 * W s → K ≤ Ysum →
      G + Λ + K - Ysum < ∑ s ∈ Icc 1 R, 3 * W s) := by sorry

end ChoresWMMS
