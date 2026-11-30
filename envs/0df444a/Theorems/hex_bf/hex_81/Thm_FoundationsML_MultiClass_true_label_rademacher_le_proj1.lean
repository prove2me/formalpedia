-- Prove2me | Theorems.hex_bf.hex_81.Thm_FoundationsML_MultiClass_true_label_rademacher_le_proj1
-- name    : FoundationsML.MultiClass.true_label_rademacher_le_proj1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T20:26:10.110434+00:00
-- url     : https://prove2.me/theorems/bf816dfb-8864-4c36-8111-8938a7071f76
-- title:
--   True-label term bound in the proof of Theorem 9.2
-- statement:
--   Let $Y=\{1,\dots,k\}$, let $H\subseteq\mathbb R^{X\times Y}$ be a uniformly bounded family of scoring functions, let $f:X\to Y$ be a labeling function and $S=(x_1,\dots,x_m)\in X^m$ a sample with labels $y_i=f(x_i)$. Then the empirical Rademacher complexity of the *true-label scores* satisfies
--
--   $$
--   \widehat{\mathfrak R}_S\big(\{x\mapsto h(x,f(x)) : h\in H\}\big)\;\le\;k\,\widehat{\mathfrak R}_S\big(\Pi_1(H)\big),
--   $$
--
--   where $\Pi_1(H)=\{x\mapsto h(x,y): h\in H,\ y\in Y\}$, i.e.
--   $$\frac1m\,\mathbb E_\sigma\Big[\sup_{h\in H}\sum_{i=1}^m\sigma_i h(x_i,y_i)\Big]\le k\,\widehat{\mathfrak R}_S(\Pi_1(H)).$$
--
--   This is the bound on the first term in the proof of Theorem 9.2. One writes $h(x_i,y_i)=\sum_{y}h(x_i,y)1_{y_i=y}$ and splits the supremum over labels. With $\epsilon_i=2\cdot 1_{y_i=y}-1$, the masked term $\sigma_i\frac{\epsilon_i+1}{2}$ is controlled using the fact that $\sigma_i\epsilon_i$ and $\sigma_i$ have the same distribution. Each label then contributes at most $\widehat{\mathfrak R}_S(\Pi_1(H))$.
--
--   **Formalization Note** Per-sample statement; the expected version follows by integrating over $S$.
-- source:
--   M. Mohri, A. Rostamizadeh, A. Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Chapter 9, proof of Theorem 9.2, p. 218 (PDF p. 235): bound on the first term, (1/m) E_sigma sup_h sum_i sigma_i h(x_i,y_i) <= k R_S(Pi_1(H)).

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1

namespace FoundationsML.MultiClass

theorem true_label_rademacher_le_proj1 {X : Type*} (k : ℕ) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M) (f : X → Fin k) (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity {g : X → ℝ | ∃ h ∈ H, g = fun x => h (x, f x)} S ≤
      (k : ℝ) * EmpiricalRademacherComplexity (Proj1 H) S := by sorry

end FoundationsML.MultiClass
