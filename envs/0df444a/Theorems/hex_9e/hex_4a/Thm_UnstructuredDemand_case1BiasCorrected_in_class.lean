-- Prove2me | Theorems.hex_9e.hex_4a.Thm_UnstructuredDemand_case1BiasCorrected_in_class
-- name    : UnstructuredDemand.case1BiasCorrected_in_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:08.304424+00:00
-- url     : https://prove2.me/theorems/9e4a2b89-0ebc-5f2c-a7c0-93d9852b8709
-- title:
--   Prop. 2: $\hat\kappa_{bc}$ lies in the asymptotically linear class K
-- statement:
--   **The bias-corrected estimator is asymptotically linear (Proposition 2, membership part).** In the combined market-level/microdata model of Case 1, let $\hat\kappa_{bc}$ be the bias-corrected estimator (11) with the plug-in weights $\hat c,\hat d_1,\dots,\hat d_\tau$ of (12)–(14). Under Assumption 1 of the paper, if $\hat\gamma=\gamma_0+o_p(T^{-1/4})$, then $\hat\kappa_{bc}$ belongs to the class (28)–(29). That is, there are $\mathcal M$-measurable weights $c$ and $d_1,\dots,d_\tau$ satisfying the orthogonality condition (29),
--
--   $$
--   \mathbb E[\dot k_t(\gamma_0)]-G'c-\sum_{t=1}^\tau M_t'd_t=0,
--   $$
--
--   such that
--
--   $$
--   \sqrt T(\hat\kappa_{bc}-\kappa_0)=\frac1{\sqrt T}\sum_{t=1}^T\big(k_t(\gamma_0)-\kappa_0-c'Z_t\hat\xi_t(\gamma_0)\big)+\sqrt T\sum_{t=1}^\tau d_t'\big(\bar m_t-m_t(\gamma_0)\big)+o_p(1).
--   $$
--
--   The weights are those of (31): $c=V^{-1}(K+GH^{-1}h)$ and $d_t=(r_tV_t)^{-1}M_tH^{-1}h$.
--
--   This is the content of the proof of Proposition 1, which shows that the remainder terms $T_{2,T}$ and $T_{3,T}$ are $o_p(1)$. It is the first half of Proposition 2, stating that $\hat\kappa_{bc}$ lies in the class K over which it is efficient.
--
--   **Formalization Note** The class is the mission's `InCase1EstimatorClass` and the estimator is `case1BiasCorrected`. The rate condition is `StochLittleO` with rate $T^{-1/4}$ (`inversePowerRate (1/4)`).
-- source:
--   arXiv:2601.05374v2 (From Unstructured Data to Demand Counterfactuals), Proposition 2, p. 37 (PDF 38) (κ̂bc belongs to K, (28)-(29)); proof of Proposition 1, pp. 46-48 (PDF 47-49), terms T1-T3 with weights (31).

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1

set_option autoImplicit false

open MeasureTheory

namespace UnstructuredDemand

theorem case1BiasCorrected_in_class
    {Ω : Type*} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
      (inversePowerRate (1 / 4))) :
    InCase1EstimatorClass E μ (case1BiasCorrected E) := by sorry

end UnstructuredDemand
