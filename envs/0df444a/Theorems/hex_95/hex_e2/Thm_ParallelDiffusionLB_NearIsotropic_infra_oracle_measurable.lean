-- Prove2me | Theorems.hex_95.hex_e2.Thm_ParallelDiffusionLB_NearIsotropic_infra_oracle_measurable
-- name    : ParallelDiffusionLB.NearIsotropic.infra_oracle_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:36:08.350795+00:00
-- url     : https://prove2.me/theorems/95e212af-b3dd-4671-8679-99713fa25b87
-- title:
--   The gated oracle and its truncations are measurable
-- statement:
--   Fix a layout, $\gamma>0$, parameters $\varepsilon,\rho$, and books with all codebooks nonempty. The product-gated oracle $(x,\sigma)\mapsto\hat s^S(x,\sigma)$ of (30) at total noise $\tau=\sqrt{\gamma^2+\sigma^2}$, and each of its $r$-truncations (37), are jointly Borel measurable on $\mathbb R^d\times(0,\infty)$. Moreover the target-level recognizing event $E(T)=\{x: a^T_\gamma(x)=1\}$ of every nonempty codebook $T$ is a Borel set.
--
--   Joint measurability in the noise level is part of the legality requirement for an oracle and is needed for the output laws of algorithms to be well defined.
--
--   **Formalization Note.** Measures on Euclidean spaces carry their Borel $\sigma$-algebras; `uniformFinset C` is the equal-weight law on a finite set, `smoothLaw μ τ` is the law of $Y+\tau Z$ and `smoothDensity μ τ` its explicit Gaussian-convolution density.
-- source:
--   Wang–Kou, Lower Bounds for Parallel Diffusion Sampling, STOC 2027 submission #660, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/660.pdf, §2.1 (legal oracles are fixed measurable maps), p. 5 and Appendix A eqs. (28)–(30), (37), pp. 23–25

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace ParallelDiffusionLB.NearIsotropic
theorem infra_oracle_measurable (L : Layout) (γ ε ρ : ℝ) (hγ : 0 < γ) (S : L.Books)
    (hS : L.booksValid S) :
    Measurable (L.oracle γ ε ρ S) ∧ (∀ r, Measurable (L.truncated γ ε ρ S r)) ∧
    (∀ (T : Finset (Cube L.m)), T.Nonempty → MeasurableSet (recognizingEvent L.B ε ρ γ T)) := by sorry
end ParallelDiffusionLB.NearIsotropic
