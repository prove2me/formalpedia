-- Prove2me | Theorems.hex_84.hex_a1.Thm_BramsonQueueing_FIFOKelly_Renewal_renewal_moments
-- name    : BramsonQueueing.FIFOKelly.Renewal.renewal_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:46.238337+00:00
-- url     : https://prove2.me/theorems/84a1c1ab-49c2-452a-b77c-a9f14220268d
-- title:
--   Moment bounds for renewal counts and largest started draws
-- statement:
--   Let $\xi_0,\xi_1,\dots$ be i.i.d. random variables on a probability space, almost surely positive and integrable. Write $R(t)=\#\{n\ge1:\xi_0+\dots+\xi_{n-1}\le t\}$ (renewal count) and $M(t)=\sup\{\xi_n:\xi_0+\dots+\xi_{n-1}\le t\}$ (largest started draw). Then $R(t)$ and $M(t)$ are measurable, and there are constants $C$ with
--   $$\mathbb E\,R(t)^2\le C(t+1)^2,\qquad \mathbb E\,M(t)\le C(t+1)\qquad(t\ge0),$$
--   and moreover $\mathbb E\,M(t)=o(t)$ as $t\to\infty$: for every $\delta>0$, $\mathbb E\,M(t)\le\delta t$ for all large $t$.
--
--   These renewal estimates are the content of Lemma 4.13 used for the uniform integrability bounds (4.88) and the residual-time bounds (4.92)–(4.93).
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), §4.4, Lemma 4.13 (4.80)-(4.83), printed pp. 116-118 (PDF 124-126)

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

namespace BramsonQueueing.FIFOKelly

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

theorem Renewal.renewal_moments {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (ξ n))
    (hind : iIndepFun ξ μ) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ)
    (hpos : ∀ᵐ ω ∂μ, 0 < ξ 0 ω) (hint : Integrable (ξ 0) μ) :
    (∀ t : ℝ, Measurable (fun ω => renewalCount (fun i => ξ i ω) t)) ∧
    (∀ t : ℝ, Measurable (fun ω => renewalMax (fun i => ξ i ω) t)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalCount (fun i => ξ i ω) t ^ 2 ∂μ ≤ ENNReal.ofReal (C * (t + 1) ^ 2)) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, renewalMax (fun i => ξ i ω) t ∂μ ≤ ENNReal.ofReal (C * (t + 1))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      ∫⁻ ω, renewalMax (fun i => ξ i ω) t ∂μ ≤ ENNReal.ofReal (δ * t)) := by sorry

end BramsonQueueing.FIFOKelly
