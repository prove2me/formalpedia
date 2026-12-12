-- Prove2me | Theorems.hex_6a.hex_e6.Thm_ExPostPrivacy_lemma_6_2
-- name    : ExPostPrivacy.lemma_6_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:08:30.295334+00:00
-- url     : https://prove2.me/theorems/6ae6feb2-dceb-59d3-9ee2-c1871969eaf1
-- title:
--   Lemma 6.2 — A fixed budget for Brownian noise reduction
-- statement:
--   For $\rho>0$ and $0<\beta<1$, let every admitted Brownian refinement satisfy Equation (3). Stop when the cumulative realized charge reaches $\rho$, allowing an infinite run. The whole release is $(\rho+2\sqrt{\rho\log(1/\beta)},\beta)$-DP.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 6.2 and Equation (3), pp. 12–13

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem lemma_6_2 {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (ρ β : ℝ) (hr : 0 < ρ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → ∀ n w, allowed (brownGate c ρ) n w →
      let h := context n w
      let M := (P.rule n h).law
      ∃ u, BNR (M x) (M x') (c.val n h) u ∧ paid c n w + u ≤ ρ) :
    let M := output P A (brownGate c ρ)
    (∀ x, IsProbabilityMeasure (M x)) ∧
    ContinualCounting.IsApproxDP adj M (ρ + 2 * Real.sqrt (ρ * Real.log (1/β))) β := by sorry

end ExPostPrivacy
