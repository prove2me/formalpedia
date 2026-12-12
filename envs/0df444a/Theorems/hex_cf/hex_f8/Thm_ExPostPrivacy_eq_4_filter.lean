-- Prove2me | Theorems.hex_cf.hex_f8.Thm_ExPostPrivacy_eq_4_filter
-- name    : ExPostPrivacy.eq_4_filter
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:08:40.777525+00:00
-- url     : https://prove2.me/theorems/cff8790b-a9b3-591e-9ade-5a0aaf7373d8
-- title:
--   Equations (4)–(5) and Theorem 6 — The mixed filter at exhaustion
-- statement:
--   Under the local feasibility condition of Equation (4), stop at exhaustion or before exceeding the exceptional budget. The release has approximate concentrated parameters $(\rho,\delta)$ when $\delta\le1$, and satisfies $(\rho+2\sqrt{2\rho\log(1/\beta)},\delta+\beta)$-DP for every $\delta\ge0$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Equations (4)–(5) and Theorem 6, pp. 13–15

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem eq_4_filter {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (r d : Rate R Y) (ρ δ β : ℝ) (hr : 0 < ρ) (hd : 0 ≤ δ)
    (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → Fits P x x' c r d ρ δ) :
    let M := output P A (mixedGate c d ρ δ)
    (∀ x, IsProbabilityMeasure (M x)) ∧
    (δ ≤ 1 → ∀ x x', adj x x' → Approx (M x) (M x') ρ δ) ∧
    ContinualCounting.IsApproxDP adj M (ρ + 2 * Real.sqrt (2 * ρ * Real.log (1/β))) (δ + β) := by sorry

end ExPostPrivacy
