-- Prove2me | Theorems.hex_82.hex_fa.Thm_ParallelDiffusionLB_NearIsotropic_infra_informationLevel_pos_lip
-- name    : ParallelDiffusionLB.NearIsotropic.infra_informationLevel_pos_lip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:56:41.803606+00:00
-- url     : https://prove2.me/theorems/82fa7ccd-c723-4426-8545-30b7cbe8d312
-- title:
--   The information level is positive and Lipschitz in $1/\tau$, $1/\tau^2$
-- statement:
--   Let $m\ge1$ and let $\alpha_\tau$ be the per-coordinate information level $\alpha_\tau=\frac1mE\,\ell_\tau(Y,Y+\tau Z)$. Then
--
--   1. $\alpha_\tau>0$ for every $\tau>0$;
--   2. for all $\tau_1,\tau_2>0$,
--   $$|\alpha_{\tau_1}-\alpha_{\tau_2}|\le 2\Big|\frac1{\tau_1^2}-\frac1{\tau_2^2}\Big|+2\Big|\frac1{\tau_1}-\frac1{\tau_2}\Big|.$$
--
--   Positivity makes the rate interval $0<\kappa_{\min}<\kappa_{\max}<\alpha_\gamma$ of Appendix A.1 nonempty; the Lipschitz bound controls the shift $\alpha_{\tilde\tau}-\alpha_\tau$ between nearby noise levels in the uniform transition width (Lemma A.11).
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, eq. (5), p. 10 and Appendix A.1 (choice $0<\kappa_{\min}<\kappa_{\max}<\alpha_\gamma$), p. 18; Lemma A.11, p. 26

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_informationLevel_pos_lip (m : ℕ) (hm : 1 ≤ m) :
    (∀ τ : ℝ, 0 < τ → 0 < informationLevel m τ) ∧
    (∀ τ₁ τ₂ : ℝ, 0 < τ₁ → 0 < τ₂ → |informationLevel m τ₁ - informationLevel m τ₂| ≤
      2 * |1 / τ₁ ^ 2 - 1 / τ₂ ^ 2| + 2 * |1 / τ₁ - 1 / τ₂|) := by sorry
end ParallelDiffusionLB.NearIsotropic
