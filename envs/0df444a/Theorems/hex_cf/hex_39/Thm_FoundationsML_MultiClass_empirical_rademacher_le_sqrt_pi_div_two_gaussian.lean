-- Prove2me | Theorems.hex_cf.hex_39.Thm_FoundationsML_MultiClass_empirical_rademacher_le_sqrt_pi_div_two_gaussian
-- name    : FoundationsML.MultiClass.empirical_rademacher_le_sqrt_pi_div_two_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:01:20.426157+00:00
-- url     : https://prove2.me/theorems/cf39ad00-36f3-5a78-bc18-e818e2afe55b
-- title:
--   Gaussian multiplier inequality: $\widehat{\mathfrak R}_S(G)\le\sqrt{\pi/2}\,\widehat{\mathfrak G}_S(G)$ for finite classes (Koltchinskii–Panchenko (2.6))
-- statement:
--   The second bound of Koltchinskii and Panchenko's Theorem 1 is stated with the Gaussian complexity $G_n(\mathcal F)$ instead of the Rademacher complexity. It rests on the Gaussian multiplier inequality $2E\|n^{-1}\sum\varepsilon_i\delta_{X_i}\|\le\sqrt{2\pi}\,E\|n^{-1}\sum g_i\delta_{X_i}\|$, their (2.6). This theorem is the corresponding comparison for the empirical complexities of a finite class.
--
--   Let $S=(z_1,\dots,z_m)$ be a sample with $m\ge1$ and $G$ a finite nonempty family of functions $Z\to\mathbb R$. Let $\sigma_1,\dots,\sigma_m$ be independent uniform signs and $g_1,\dots,g_m$ independent standard Gaussians. Then
--   $$
--   \widehat{\mathfrak R}_S(G)=\mathbb E_\sigma\Big[\max_{f\in G}\frac1m\sum_{i=1}^m\sigma_if(z_i)\Big]\ \le\ \sqrt{\frac\pi2}\;\mathbb E_g\Big[\max_{f\in G}\frac1m\sum_{i=1}^mg_if(z_i)\Big]=\sqrt{\frac\pi2}\,\widehat{\mathfrak G}_S(G).
--   $$
--
--   The constant $\sqrt{\pi/2}=1/\mathbb E|g_1|$ comes from writing a Gaussian as an independent sign times its absolute value.
--
--   **Formalization Note** The Rademacher side is `FoundationsML.MultiClass.EmpiricalRademacherComplexity` of the finite set $G$. The Gaussian side is the Bochner integral of $v\mapsto\max_{f\in G}\frac1m\sum_iv_if(z_i)$ against the product measure $\prod_{i<m}\mathcal N(0,1)$ (`Measure.pi fun _ => gaussianReal 0 1`). Finiteness of $G$ makes the maximum continuous and integrable.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Theorem 1 (second bound), p. 7, inequality (2.6): 2E||n^{-1} sum eps_i delta_{X_i}|| <= sqrt(2 pi) E||n^{-1} sum g_i delta_{X_i}|| (Gaussian multiplier inequality, van der Vaart-Wellner pp. 108-109); empirical version for finite classes with constant sqrt(pi/2) = 1/E|g|

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real FoundationsML.MultiClass
theorem empirical_rademacher_le_sqrt_pi_div_two_gaussian {Z : Type*} (m : ℕ) (hm : 0 < m) (S : Fin m → Z) (G : Finset (Z → ℝ))
    (hG : G.Nonempty) :
    EmpiricalRademacherComplexity (↑G : Set (Z → ℝ)) S ≤
      Real.sqrt (π / 2) * ∫ g : Fin m → ℝ,
        G.sup' hG (fun f => (1 / (m : ℝ)) * ∑ i, g i * f (S i))
          ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
