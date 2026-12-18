-- Prove2me | Theorems.hex_73.hex_18.Thm_UnstructuredDemand_case1_micro_asymptotics
-- name    : UnstructuredDemand.case1_micro_asymptotics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:37:39.780026+00:00
-- url     : https://prove2.me/theorems/7318357d-fd19-5c32-8919-53e6a08dafe5
-- title:
--   Case 1 microdata: $\sqrt T(\bar m_t-m_t)=O_p(1)$ and $\hat V_t\to_p r_tV_t$
-- statement:
--   **Microdata asymptotics in Case 1.** Consider the combined market-level/microdata model of Case 1 under Assumption 1. Fix a microdata market $t\in\{1,\dots,\tau\}$, with $N_t=N_t(T)$ micro observations $m_{1t},\dots,m_{N_tt}\in\mathbb R^{d_m}$, sample mean $\bar m_t$ and model mean $m_t(\gamma_0)=\mathbb E[m_{it}\mid\mathcal M]$. Let $V_t=\operatorname{Var}(m_{it}\mid\mathcal M)$ and $T/N_t\to r_t\in(0,\infty)$. Then:
--
--   1. for every coordinate $j$, $\sqrt T\,(\bar m_{tj}-m_{tj}(\gamma_0))=O_p(1)$: for every $\eta>0$ there is $K>0$ with
--   $$
--   \limsup_{T\to\infty}\Pr\big(|\sqrt T(\bar m_{tj}-m_{tj}(\gamma_0))|\ge K\big)\le\eta;
--   $$
--   2. the rescaled micro covariance estimator $\hat V_t=\frac{T}{N_t}\Big(\frac1{N_t}\sum_{i=1}^{N_t}m_{it}m_{it}'-\bar m_t\bar m_t'\Big)$ satisfies
--   $$
--   \hat V_t\ \xrightarrow{p}\ r_tV_t \quad\text{entrywise.}
--   $$
--
--   These are the two microdata facts used in the proof of Proposition 1 (terms $T_{2,T,b}$ and the consistency $\hat V_t\to_p r_tV_t$, which the paper derives from Lemma 1 of Andrews (2005)). The micro observations are only conditionally independent given $\mathcal M$, with a conditional $(2+\delta)$-moment bound, and the limit $V_t$ is a random, $\mathcal M$-measurable matrix.
--
--   **Formalization Note** $O_p(1)$ is stated explicitly with outer probability, since the platform has no stochastic big-O predicate. The convergence of $\hat V_t$ is `InProbability` toward the random limit `E.r t * E.microCov t w j k`.
-- source:
--   arXiv:2601.05374v2 (From Unstructured Data to Demand Counterfactuals), proof of Proposition 1, p. 47 (PDF 48): 'It follows by Lemma 1 of Andrews (2005) and Assumption 1(ii)(iv) that V̂t →p rtVt' and the tightness of √Nt(m̄t − mt(γ0)) used for T2,T,b.

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1

set_option autoImplicit false

open Filter MeasureTheory

namespace UnstructuredDemand

theorem case1_micro_asymptotics
    {Ω : Type*} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA1 : Case1Assumption1 E μ) (t : Fin τ) :
    (∀ j : Fin dm, ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      μ {w | K ≤ |Real.sqrt (n : ℝ) * (microBar E n t w j - E.microModel t E.γ0 w j)|} ≤
        ENNReal.ofReal η) ∧
    (∀ j k : Fin dm, InProbability μ (fun n w ↦ case1VHatMicro E n t w j k)
      (fun w ↦ E.r t * E.microCov t w j k)) := by sorry

end UnstructuredDemand
