-- Prove2me | Theorems.hex_be.hex_c7.Thm_ParallelDiffusionLB_NearIsotropic_infra_blockScore_sub_nullScore
-- name    : ParallelDiffusionLB.NearIsotropic.infra_blockScore_sub_nullScore
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:03.136197+00:00
-- url     : https://prove2.me/theorems/bec7186d-4a04-475c-8dd1-89443f9329ea
-- title:
--   Codebook score and null score differ by at most $2\sqrt m/\tau^2$
-- statement:
--   Let $S\subseteq\{-1,+1\}^m$ be a nonempty codebook and $\tau>0$. For every $x\in\mathbb R^m$,
--   $$\big\|s^S_\tau(x)-s^0_\tau(x)\big\|_2\le\frac{2\sqrt m}{\tau^2},$$
--   where $s^S_\tau$ is the score of $\mathrm{Unif}(S)*N(0,\tau^2I_m)$ and $s^0_\tau$ the score of the smoothed full cube. Both posterior means lie in $[-1,1]^m$, so their difference has norm at most $2\sqrt m$.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, Lemma A.3 eq. (21), p. 21

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_blockScore_sub_nullScore {m : ℕ} (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ)
    (hτ : 0 < τ) (x : E m) :
    ‖blockScore S τ x - nullScore m τ x‖ ≤ 2 * Real.sqrt m / τ ^ 2 := by sorry
end ParallelDiffusionLB.NearIsotropic
