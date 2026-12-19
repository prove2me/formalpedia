-- Prove2me | Theorems.hex_56.hex_02.Thm_UnstructuredDemand_C1_case1_expansion_explicit
-- name    : UnstructuredDemand.C1.case1_expansion_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:48:41.863804+00:00
-- url     : https://prove2.me/theorems/56026eb6-350d-56b6-b128-e83c309deab4
-- title:
--   Case 1: the bias-corrected estimator is linear with the efficient weights (13)-(14)
-- statement:
--   Under Assumption 1 and the rate condition $\hat\gamma-\gamma_0=o_p(n^{-1/4})$, there exist $\mathcal M$-measurable weights $c\in\mathbb R^{d_z}$ and $d_1,\dots,d_\tau\in\mathbb R^{d_m}$ with the following three properties.
--
--   1. **Orthogonality (29).** Almost surely,
--   $$\mathbb E[\dot k(\gamma_0)]-G'c-\sum_{t=1}^{\tau}M_t'd_t=0.$$
--   2. **Linear expansion (28).** The bias-corrected estimator satisfies
--   $$\sqrt n(\hat\kappa^{bc}-\kappa_0)=\frac{1}{\sqrt n}\sum_{i=1}^{n}\big(k_i(\gamma_0)-\kappa_0-c'm_i(\gamma_0)\big)+\sqrt n\sum_{t=1}^{\tau}d_t'\big(\bar m_t-m_t(\gamma_0)\big)+o_p(1).$$
--   3. **Efficient variance (27).** Almost surely,
--   $$\operatorname{Var}(k)+c'Vc-2c'K+\sum_{t=1}^{\tau}r_t\,d_t'V_td_t=\operatorname{Var}(k_t(\gamma_0))+h'H^{-1}h-K'V^{-1}K .$$
--
--   The weights are the probability limits $c=V^{-1}(K+GH^{-1}h)$ and $d_t=(r_tV_t)^{-1}M_tH^{-1}h$ of the estimated weights (13)-(14). This is the part of the proof of Proposition 1 that shows the terms $T_{2,T}$ and $T_{3,T}$ are negligible and that substituting $c,d$ gives the variance (27).
--
--   **Formalization Note** The three properties are the platform predicates `Case1OrthogonalWeights`, `HasCase1LinearExpansion` and the identity `case1ClassVariance = case1Variance` a.e.
-- source:
--   Hong et al., From Unstructured Data to Demand Counterfactuals, arXiv:2601.05374v2, proof of Proposition 1, pp. 45-47 (PDF 46-48): decomposition into T_{1,T},T_{2,T},T_{3,T} and substitution of c,d into the variance, giving (27)

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace UnstructuredDemand.C1

theorem case1_expansion_explicit {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    ∃ (c : Ω → Vec dz) (d : Ω → Fin τ → Vec dm),
      Case1OrthogonalWeights E μ c d ∧ HasCase1LinearExpansion E μ (case1BiasCorrected E) c d ∧
      case1ClassVariance E μ c d =ᵐ[μ] case1Variance E μ := by sorry

end UnstructuredDemand.C1
