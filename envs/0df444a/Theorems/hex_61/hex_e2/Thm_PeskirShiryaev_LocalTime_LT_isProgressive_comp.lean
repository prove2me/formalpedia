-- Prove2me | Theorems.hex_61.hex_e2.Thm_PeskirShiryaev_LocalTime_LT_isProgressive_comp
-- name    : PeskirShiryaev.LocalTime.LT.isProgressive_comp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:48.726739+00:00
-- url     : https://prove2.me/theorems/61e201e3-acea-4d12-8670-8eb877440fcd
-- title:
--   Functions of a continuous adapted process are progressive
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$.
--
--   Let $X$ be an adapted process with continuous paths and $g:\mathbb R_{\ge0}\times\mathbb R\to\mathbb R$ jointly Borel measurable. Then the process $(t,\omega)\mapsto g(t,X_t(\omega))$ is progressively measurable.
-- source:
--   Peskir, G. and Shiryaev, A., Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Ch. I §3.3–3.5 (stochastic integral, Itô formula (3.4.x), Tanaka formula and local time (3.5.x), local time-space formula (3.5.9)); Peskir, A change-of-variable formula with local time on curves, J. Theoret. Probab. 18 (2005) 499–535; Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV (stochastic integration), Ch. VI (local time).

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem PeskirShiryaev.LocalTime.LT.isProgressive_comp {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hXa : Adapted ℱ X) {g : ℝ≥0 → ℝ → ℝ}
    (hg : Measurable (fun z : ℝ≥0 × ℝ => g z.1 z.2)) :
    IsProgressive ℱ (fun t ω => g t (X t ω)) := by sorry
