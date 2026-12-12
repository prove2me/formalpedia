-- Prove2me | Theorems.hex_9d.hex_42.Thm_ExPostPrivacy_predictable_concentration
-- name    : ExPostPrivacy.predictable_concentration
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:31:02.349109+00:00
-- url     : https://prove2.me/theorems/9d42211f-20af-5b81-bd32-afb16ebd4bc3
-- title:
--   Approximate concentration under predictable cumulative caps
-- statement:
--   Admit each request if the predictable sums of the proposed concentration and exceptional allowances are at most $\rho$ and $\delta$ respectively, refusing permanently at the first excess. Allow zero-cost rounds, including those following exact exhaustion. If the conditional good laws witness approximate concentration on every admitted history, the masked laws are probabilities and satisfy approximate $(\rho,\delta)$-zCDP.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Theorem 2, p. 6. Supporting result for the textbook formulation.

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open PrivInfoHier.Main MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ExPostPrivacy

theorem predictable_concentration {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (r d : Rate R Y)
    (ρ δ : ℝ) (hr : 0 ≤ ρ) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    let g : Gate R Y := fun n w => quote r n w ≤ ρ ∧ quote d n w ≤ δ
    (∀ x x', adj x x' → ∃ H : Process X R Y, ∀ n w,
      allowed g n w →
        let h := context n w
        let M := (P.rule n h).law
        let L := (H.rule n h).law
        Good (M x) (M x') (L x) (L x') (r.val n h) (d.val n h)) →
    let M := output P A g
    (∀ x, IsProbabilityMeasure (M x)) ∧ ∀ x x', adj x x' → Approx (M x) (M x') ρ δ := by sorry

end ExPostPrivacy
