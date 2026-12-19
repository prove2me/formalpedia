-- Prove2me | Theorems.hex_72.hex_59.Thm_UniformKIV_U_bounded
-- name    : UniformKIV.U_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:13:47.033126+00:00
-- url     : https://prove2.me/theorems/7259209b-8491-53de-a534-d91d13a0ee47
-- title:
--   The influence summand $U_i$ is measurable and almost surely bounded
-- statement:
--   Under the maintained conditions of Section 2.1 (bounded measurable feature maps, $|\varepsilon|\le\bar\sigma$ almost surely) and for $\mu,\lambda>0$, the pre-Gaussian summand
--
--   $$U_i=T_{\mu,\lambda}^{-1}\{M_i+M_i^*+N_i\}(h_0-h_{\mu,\lambda})+T_{\mu,\lambda}^{-1}S^*(S_z+\mu)^{-1}\phi(Z_i)\varepsilon_i$$
--
--   is an (almost everywhere strongly) measurable function of the observation $(Z_i,X_i,Y_i)$, and there is a constant $a$ with $\|U_i\|_{H_x}\le a$ almost surely.
--
--   This is the qualitative content of Lemma D.6 (Bounded $U_i$), which gives an explicit $a$. It makes $\Sigma=E(U_i\otimes U_i^*)$ a well-defined trace-class covariance and $E\|U_i\|^2$ finite.
-- source:
--   Lob, Singh and Vijaykumar, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, definition of U_i (p. 10) and Lemma D.6 (Bounded U_i, p. 53).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model

open scoped InnerProductSpace
open MeasureTheory UniformKIV

theorem UniformKIV.U_bounded {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    AEStronglyMeasurable (U M μ lam) M.P ∧ ∃ a : ℝ, ∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ a := by sorry
