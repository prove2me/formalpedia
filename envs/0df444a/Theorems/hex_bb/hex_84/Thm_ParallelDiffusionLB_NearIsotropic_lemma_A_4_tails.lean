-- Prove2me | Theorems.hex_bb.hex_84.Thm_ParallelDiffusionLB_NearIsotropic_lemma_A_4_tails
-- name    : ParallelDiffusionLB.NearIsotropic.lemma_A_4_tails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:02.109089+00:00
-- url     : https://prove2.me/theorems/bb84b5ef-8e5b-4edf-90ab-806aebfffc50
-- title:
--   Lemma A.4 (first part): symmetry, mean and Gaussian tails of the information density
-- statement:
--   Let $m\ge1$ and $\tau>0$. For $y\in\{-1,+1\}^m$ and $Z\sim N(0,I_m)$ consider the information density $\ell_\tau(y,y+\tau Z)$. Then:
--
--   1. its law is the same for all $y$;
--   2. its mean is $m\alpha_\tau$;
--   3. for either sign and every $t\ge0$,
--   $$\Pr_Z\Big[\pm\big(\ell_\tau(y,y+\tau Z)-m\alpha_\tau\big)\ge t\Big]\le\exp\Big(-\frac{\tau^2t^2}{8m}\Big).$$
--
--   This is the part of Lemma A.4 used for gate acceptance and the dense-block estimate; the nearby-noise inequality (24) is not included.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, Lemma A.4, eq. (23), p. 21

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem lemma_A_4_tails (m : ℕ) (hm : 1 ≤ m) :
    ∀ τ : ℝ, 0 < τ →
      (∀ y y' : Cube m,
        (stdGaussian (E m)).map (fun z => logLikelihood τ y (vertex y + τ • z)) =
        (stdGaussian (E m)).map (fun z => logLikelihood τ y' (vertex y' + τ • z))) ∧
      (∀ y : Cube m,
        (∫ z, logLikelihood τ y (vertex y + τ • z) ∂(stdGaussian (E m))) =
          m * informationLevel m τ) ∧
      (∀ y : Cube m, ∀ sign : ℝ, (sign = 1 ∨ sign = -1) → ∀ t : ℝ, 0 ≤ t →
        (stdGaussian (E m)).real {z | t ≤
          sign * (logLikelihood τ y (vertex y + τ • z) - m * informationLevel m τ)} ≤
          Real.exp (-(τ ^ 2 * t ^ 2) / (8 * m))) := by sorry
end ParallelDiffusionLB.NearIsotropic
