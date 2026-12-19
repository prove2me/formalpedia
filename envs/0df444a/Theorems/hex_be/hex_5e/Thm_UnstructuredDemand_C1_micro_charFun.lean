-- Prove2me | Theorems.hex_be.hex_5e.Thm_UnstructuredDemand_C1_micro_charFun
-- name    : UnstructuredDemand.C1.micro_charFun
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:53:44.054094+00:00
-- url     : https://prove2.me/theorems/be5ef75c-828d-5c4f-beab-05e4bb598dbb
-- title:
--   Case 1: conditional CLT for the microdata part of the linear term
-- statement:
--   Under Assumption 1, let $d_1,\dots,d_\tau$ be $\mathcal M$-measurable weights and write
--   $$L^M_n(d)=\sqrt n\sum_{t=1}^{\tau}d_t'\big(\bar m_t-m_t(\gamma_0)\big),\qquad \sigma^2_M(d)=\sum_{t=1}^{\tau}r_t\,d_t'V_td_t .$$
--   Here $\bar m_t$ is the average of the $N_t(n)$ micro observations of microdata market $t$, $V_t$ is their conditional covariance given $\mathcal M$, and $n/N_t(n)\to r_t$. Then for every $\mathcal M$-measurable complex random variable $\Phi$ with $|\Phi|\le1$ and every $t\in\mathbb R$,
--
--   $$
--   \mathbb E\big[\Phi\,e^{\,itL^M_n(d)}\big]\longrightarrow\mathbb E\big[\Phi\,e^{-t^2\sigma^2_M(d)/2}\big].
--   $$
--
--   Equivalently, $L^M_n(d)$ converges $\mathcal M$-stably to a centered mixed Gaussian with $\mathcal M$-measurable variance $\sigma^2_M(d)$. This is the microdata component of the joint $\mathcal M$-stable limit of $T_{1,T}$ in the proof of Proposition 1, where the paper uses the conditional i.i.d. structure of the micro observations given $\mathcal M$ and the conditional moment bound of Assumption 1(ii).
--
--   **Formalization Note** $L^M_n$ and $\sigma^2_M$ are `microLin` and `microVar` from the definition `UnstructuredDemand_Case1Lin`.
-- source:
--   Hong et al., From Unstructured Data to Demand Counterfactuals, arXiv:2601.05374v2, proof of Proposition 1, p. 46 (PDF 47): joint M-stable limit of T_{1,T}, micro component sqrt(T)(m̄_t - m_t(γ0)) with variance r_t V_t

import Definitions.hex_bb.hex_7c.Def_UnstructuredDemand_Case1Lin

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace UnstructuredDemand.C1

theorem micro_charFun {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (d : Ω → Fin τ → Vec dm) (hd : ∀ t, Measurable[E.conditioning] (fun w ↦ d w t))
    (Φ : Ω → ℂ) (hΦ : Measurable[E.conditioning] Φ) (hΦb : ∀ w, ‖Φ w‖ ≤ 1) (t : ℝ) :
    Tendsto (fun n => ∫ w, Φ w * Complex.exp (((t * microLin E d n w : ℝ) : ℂ) * Complex.I) ∂μ)
      atTop (𝓝 (∫ w, Φ w * ((Real.exp (-(t ^ 2 * microVar E d w) / 2) : ℝ) : ℂ) ∂μ)) := by sorry

end UnstructuredDemand.C1
