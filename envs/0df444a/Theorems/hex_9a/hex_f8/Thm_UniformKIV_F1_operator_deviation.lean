-- Prove2me | Theorems.hex_9a.hex_f8.Thm_UniformKIV_F1_operator_deviation
-- name    : UniformKIV.F1_operator_deviation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:34:51.328645+00:00
-- url     : https://prove2.me/theorems/9af869f8-2a05-5b3b-b312-131bd6344144
-- title:
--   Lemma E.10 (deterministic form): $\|T_{\mu,\lambda}^{-1}(\hat T_\mu-T_\mu)\|\le\delta$
-- statement:
--   Consider a KIV model satisfying the standing conditions ($\|\psi\|\le\kappa_x$, $\|\phi\|\le\kappa_z$), a sample of size $n\ge1$, and $\mu,\lambda>0$. Write $\kappa=\kappa_x\kappa_z$, $T_\mu=S^*(S_z+\mu)^{-1}S$, $\hat T_\mu=\hat S^*(\hat S_z+\mu)^{-1}\hat S$ and $T_{\mu,\lambda}=T_\mu+\lambda$. Suppose the sample satisfies
--
--   1. $\|\hat S-S\|_{op}\le\tilde\gamma_1$,
--   2. $\|\hat S_z-S_z\|_{op}\le\tilde\gamma_z$,
--   3. $\|(S_z+\mu)^{-1}(\hat S_z-S_z)\|_{op}\le\delta_z$.
--
--   Then
--
--   $$\big\|T_{\mu,\lambda}^{-1}(\hat T_\mu-T_\mu)\big\|_{op}\le\delta:=\frac{\kappa\delta_z\tilde\gamma_1+\tilde\gamma_1^2}{\lambda\mu}+\frac{\tilde\gamma_z\kappa_x}{2\sqrt\lambda\,\mu}+\frac{\tilde\gamma_1}{2\sqrt{\lambda\mu}}+\frac{\tilde\gamma_1\kappa_x}{\lambda\sqrt\mu}.$$
--
--   The rate symbols are those of Lemmas E.3–E.5. This is the deterministic content of Lemma E.10: the operator deviation is split into three resolvent differences and each piece is bounded on the events of Lemmas E.3–E.5. It feeds the empirical linearization (Lemmas F.3–F.4) that compares $\hat T_{\mu,\lambda}^{-1}$ with $T_{\mu,\lambda}^{-1}$ in Theorem F.1.
--
--   **Formalization Note.** The three events are taken as hypotheses (Lemma E.10 states the conclusion on their intersection, which has probability at least $1-2\eta$). The rate symbols are `gt1`, `gtz`, `deltaZ`, `deltaOp` of `UniformKIV_Rates`.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Lemma E.10 (pp. 59–60), using Lemmas E.2, E.3, E.4, F.2 and B.3.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.F1_operator_deviation {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (μ lam η : ℝ) (hμ : 0 < μ) (hlam : 0 < lam)
    (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (hγ1 : ‖SHat M n D - S M‖ ≤ gt1 κx κz n η)
    (hγz : ‖SzHat M n D - Sz M‖ ≤ gtz κz n η)
    (hδz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ deltaZ M κz n μ η) :
    ‖TmlInv M μ lam ∘L (TmuHat M n D μ - Tmu M μ)‖ ≤ deltaOp M κx κz n μ lam η := by sorry
