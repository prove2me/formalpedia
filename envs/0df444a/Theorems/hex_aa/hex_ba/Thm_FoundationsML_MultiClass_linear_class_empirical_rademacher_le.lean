-- Prove2me | Theorems.hex_aa.hex_ba.Thm_FoundationsML_MultiClass_linear_class_empirical_rademacher_le
-- name    : FoundationsML.MultiClass.linear_class_empirical_rademacher_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:43:36.996143+00:00
-- url     : https://prove2.me/theorems/aaba8385-5525-4eb2-8ccf-4e9bd2cebd27
-- title:
--   Empirical Rademacher complexity of norm-bounded linear functionals
-- statement:
--   Let $\mathbb H$ be a real inner product space, $\Phi:X\to\mathbb H$ a feature map, $m\ge1$, and $S=(x_1,\dots,x_m)\in X^m$ a sample with $\|\Phi(x_i)\|\le r$ for all $i$. For $\Lambda\ge 0$ let $\mathcal L_\Lambda=\{x\mapsto\langle w,\Phi(x)\rangle : \|w\|\le\Lambda\}$. Then
--
--   $$
--   \widehat{\mathfrak R}_S(\mathcal L_\Lambda)\;\le\;\sqrt{\frac{r^2\Lambda^2}{m}}.
--   $$
--
--   This is the per-sample inequality behind Proposition 9.3: for kernel-based multi-class hypotheses with $\|W\|_{\mathbb H,p}\le\Lambda$ every weight vector satisfies $\|w_l\|\le\Lambda$, so $\Pi_1(H_{K,p})\subseteq\mathcal L_\Lambda$, and the bound follows from Cauchy-Schwarz and Jensen's inequality exactly as in the book's proof.
--
--   **Formalization Note** Uses the corrected `_v2` empirical Rademacher complexity. The bound is stated for each fixed sample, which is the form needed downstream.
-- source:
--   M. Mohri, A. Rostamizadeh, A. Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Chapter 9, proof of Proposition 9.3, p. 220 (PDF p. 237): Cauchy-Schwarz then Jensen, per sample.

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

theorem linear_class_empirical_rademacher_le {X Hb : Type*} [NormedAddCommGroup Hb]
    [InnerProductSpace ℝ Hb] (Φ : X → Hb) (m : ℕ) (hm : 0 < m) (S : Fin m → X)
    (r Λ : ℝ) (hr : 0 ≤ r) (hΛ : 0 ≤ Λ) (hS : ∀ i, ‖Φ (S i)‖ ≤ r) :
    EmpiricalRademacherComplexity
        {g : X → ℝ | ∃ w : Hb, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)} S ≤
      Real.sqrt (r ^ 2 * Λ ^ 2 / m) := by sorry

end FoundationsML.MultiClass
