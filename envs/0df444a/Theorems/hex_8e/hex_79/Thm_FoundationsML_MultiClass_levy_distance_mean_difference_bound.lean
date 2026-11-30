-- Prove2me | Theorems.hex_8e.hex_79.Thm_FoundationsML_MultiClass_levy_distance_mean_difference_bound
-- name    : FoundationsML.MultiClass.levy_distance_mean_difference_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:06:16.869496+00:00
-- url     : https://prove2.me/theorems/8e79d222-e30a-5703-bc8d-8f65b78438c6
-- title:
--   $\big|\int x\,d\mu-\int x\,d\nu\big|\le(2M+1)\,L(F_\mu,F_\nu)$ for laws on $[-M,M]$ (Koltchinskii–Panchenko, bound (4.6))
-- statement:
--   In the proof of their Theorem 7, Koltchinskii and Panchenko bound the difference of two means by the Lévy distance of the corresponding distribution functions. This is the step (4.6) that turns uniform convergence of empirical margin distributions into the Glivenko–Cantelli property of the clipped class $\mathcal F_M$.
--
--   Let $\mu,\nu$ be probability measures on $\mathbb R$ concentrated on $[-M,M]$, where $M\ge0$, with distribution functions $F_\mu(t)=\mu((-\infty,t])$ and $F_\nu(t)=\nu((-\infty,t])$. Let
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon,\ G(t)\le F(t+\varepsilon)+\varepsilon\ \ \forall t\}
--   $$
--   be the Lévy distance. Then
--   $$
--   \Big|\int x\,d\mu(x)-\int x\,d\nu(x)\Big|\ \le\ (2M+1)\,L(F_\mu,F_\nu).
--   $$
--
--   Applied to $\mu=P_n\circ f^{-1}$ and $\nu=P\circ f^{-1}$ for $f\in\mathcal F_M$, it gives $|P_nf-Pf|\le(2M+1)L(F_{n,f},F_f)$, hence $\|P_n-P\|_{\mathcal F_M}\le(2M+1)\sup_fL(F_{n,f},F_f)$.
--
--   **Formalization Note** "Concentrated on $[-M,M]$" is the hypothesis $\mu([-M,M]^{\mathrm c})=0$. The distribution function is $t\mapsto\mu.\mathrm{real}((-\infty,t])$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, proof of Theorem 7, p. 19: the bound |int_{-M}^{M} t d(F - G)(t)| <= c L(F, G) for distribution functions on [-M, M], used in (4.6); measure form with explicit constant c = 2M + 1

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory
theorem levy_distance_mean_difference_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (M : ℝ)
    (hM : 0 ≤ M) (hμ : μ (Set.Icc (-M) M)ᶜ = 0) (hν : ν (Set.Icc (-M) M)ᶜ = 0) :
    |∫ x, x ∂μ - ∫ x, x ∂ν| ≤ (2 * M + 1) *
      sInf {ε : ℝ | 0 < ε ∧ ∀ t, μ.real (Set.Iic t) ≤ ν.real (Set.Iic (t + ε)) + ε ∧
        ν.real (Set.Iic t) ≤ μ.real (Set.Iic (t + ε)) + ε} := by sorry

end FoundationsML.MultiClass
