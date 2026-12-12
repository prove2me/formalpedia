-- Prove2me | Theorems.hex_69.hex_a3.Thm_ExPostPrivacy_concentrated
-- name    : ExPostPrivacy.concentrated
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:08:50.534921+00:00
-- url     : https://prove2.me/theorems/69a30f67-c998-5fbf-9a90-1bf3bb939155
-- title:
--   The unified transcript retains approximate concentration
-- statement:
--   For $0\le\delta\le1$, a shared budget $\rho$ gives the full stopped law a pair of good components with weights at least $1-\delta$ and two-sided Rényi bounds $\alpha\rho$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Equation (5) and proof of Theorem 6

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem concentrated {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (u d : Rate R Y) (ρ δ : ℝ) (hr : 0 < ρ) (hd : 0 ≤ δ)
    (hd' : δ ≤ 1) (hs : ∀ x x', adj x x' → Joint P x x' c u d ρ δ) :
    let M := output P A (shared c u d ρ δ)
    (∀ x, IsProbabilityMeasure (M x)) ∧ ∀ x x', adj x x' → Approx (M x) (M x') ρ δ := by sorry

end ExPostPrivacy
