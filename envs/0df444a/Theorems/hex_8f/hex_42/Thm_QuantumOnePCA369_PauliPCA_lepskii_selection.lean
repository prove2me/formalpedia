-- Prove2me | Theorems.hex_8f.hex_42.Thm_QuantumOnePCA369_PauliPCA_lepskii_selection
-- name    : QuantumOnePCA369.PauliPCA.lepskii_selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:16:28.533985+00:00
-- url     : https://prove2.me/theorems/8f42e183-dc06-47e7-b8d1-32d3d1fb5956
-- title:
--   Lepskii selection: $i_0\le i^*$ and $\|\hat X_{i_0}-T\|\le12t_{i^*}$ (proof of Lemma 3.2)
-- statement:
--   Let $(E,d)$ be a (pseudo)metric space. Let $\hat X_0,\hat X_1,\dots\in E$ be candidate estimates of a target $T\in E$, let $t_0\le t_1\le\cdots$ be a nondecreasing sequence of radii, and let $i^*\le I$. Suppose the candidates are accurate from $i^*$ on:
--   $$d(\hat X_i,T)\le4t_i\qquad(i^*\le i\le I).$$
--   Let $i_0$ be the index selected by Lepskii's rule, the smallest index such that
--   $$d(\hat X_{i_0},\hat X_i)\le8t_i\quad\text{for all }i_0<i\le I .$$
--   Formally, $i_0$ satisfies the condition and no $j<i_0$ does. Then
--   $$i_0\le i^*\qquad\text{and}\qquad d(\hat X_{i_0},T)\le12\,t_{i^*}.$$
--
--   This is the deterministic core of the proof of Lemma 3.2 (Lepskii's method). There $E$ is the space of Hermitian matrices with the spectral norm, $T=\mathbb EX$, and $t_i=\sqrt{\beta_i^2\log(4dI/\delta)/M}$. The constant $12$ improves the paper's $16$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 8): "Now consider the smallest $i^*$ such that $\beta_{i^*}^2\ge\beta^2$ ... for all $i\ge i^*$, a triangle inequality gives $\|\hat X_i-\hat X_{i^*}\|_\infty\le8\sqrt{\beta_i^2\log(4dI/\delta)/M}$. Hence, conditioned on success, $i_0\le i^*$, and another triangle inequality gives $\|\hat X_{i_0}-\mathbb EX_{i,m}\|_\infty\le16\sqrt{\beta_{i^*}^2\log(4dI/\delta)/M}$." Algorithm 1, line 7.

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_selection :
    ∀ {E : Type} [PseudoMetricSpace E] (Xh : ℕ → E) (T : E) (t : ℕ → ℝ) (I istar i0 : ℕ),
      Monotone t → istar ≤ I →
      (∀ i, istar ≤ i → i ≤ I → dist (Xh i) T ≤ 4 * t i) →
      (∀ i, i0 < i → i ≤ I → dist (Xh i0) (Xh i) ≤ 8 * t i) →
      (∀ j, j < i0 → ¬ ∀ i, j < i → i ≤ I → dist (Xh j) (Xh i) ≤ 8 * t i) →
      i0 ≤ istar ∧ dist (Xh i0) T ≤ 12 * t istar := by sorry

end QuantumOnePCA369.PauliPCA
