-- Prove2me | Theorems.hex_58.hex_21.Thm_ExPostPrivacy_conversion
-- name    : ExPostPrivacy.conversion
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:04:31.008387+00:00
-- url     : https://prove2.me/theorems/582142b9-40ad-5bba-bbd3-316d0b42c3be
-- title:
--   From approximate concentration to event privacy
-- statement:
--   If the two good laws have weight at least $1-\delta$ and both Rényi divergences are at most $\alpha\rho$ at every order $\alpha>1$, then the mechanism is $(\rho+2\sqrt{\rho\log(1/\beta)},\delta+\beta)$-DP.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 2.3

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem conversion {X Y : Type} [MeasurableSpace Y] (adj : X → X → Prop)
    (M : X → Measure Y) (hp : ∀ x, IsProbabilityMeasure (M x))
    (ρ δ β : ℝ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ) (hb : 0 < β) (hb' : β < 1)
    (hz : ∀ x x', adj x x' → Approx (M x) (M x') ρ δ) :
    ContinualCounting.IsApproxDP adj M (convert ρ β) (δ + β) := by sorry

end ExPostPrivacy
