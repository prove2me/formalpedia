-- Prove2me | Theorems.hex_a3.hex_fe.Thm_UniformKIV_gaussian_sq_norm_eq
-- name    : UniformKIV.gaussian_sq_norm_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:17.356362+00:00
-- url     : https://prove2.me/theorems/a3fe8c05-d2e2-5b48-b189-7f0f859ef9ac
-- title:
--   Second moment of a Gaussian element with covariance $E(f\otimes f^*)$
-- statement:
--   Let $H$ be a separable real Hilbert space, $(\Omega,P)$ a probability space, and $f:\Omega\to H$ an (almost everywhere strongly) measurable map with $E\|f\|^2<\infty$. Let $Z$ be a centred Gaussian random element of $H$ whose covariance operator is
--
--   $$\Sigma=E\{f\otimes f^*\},\qquad\text{i.e. }\langle Z,h\rangle\sim N\big(0,\langle h,\Sigma h\rangle\big)\text{ for every }h\in H .$$
--
--   Then
--
--   $$E\|Z\|_H^2=E\|f\|_H^2 .$$
--
--   In the paper this is the identity $E\|Z\|^2=\operatorname{tr}\Sigma=E\|U_i\|^2$ used in step 2 of the proof of Lemma D.3, where $\Sigma=E(U_i\otimes U_i^*)$ and the covariance trace is computed as $E\|U_i\|^2$ in the proof of Lemma D.2.
--
--   **Formalization Note.** The Gaussian law is described through its one-dimensional projections (`IsGaussianWithCov`); the trace is not used, both sides being written as second moments.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, proof of Lemma D.3, step 2 (p. 48): E||Z||^2 = tr(Sigma); proof of Lemma D.2 (p. 45): tr(Sigma_22) = E||U_i2||^2.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.gaussian_sq_norm_eq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E) (hf : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P)
    (ν : Measure E) (hν : IsGaussianWithCov ν (∫ ω, outer (f ω) (f ω) ∂P)) :
    ∫ z, ‖z‖ ^ 2 ∂ν = ∫ ω, ‖f ω‖ ^ 2 ∂P := by sorry
