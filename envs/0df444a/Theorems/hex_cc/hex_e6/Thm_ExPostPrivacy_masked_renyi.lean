-- Prove2me | Theorems.hex_cc.hex_e6.Thm_ExPostPrivacy_masked_renyi
-- name    : ExPostPrivacy.masked_renyi
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:39:34.197102+00:00
-- url     : https://prove2.me/theorems/cce67155-f52d-5063-8bd1-ad3268db983c
-- title:
--   One direction of stopped Rényi composition with observed debits
-- statement:
--   Fix one ordered pair of inputs and a Rényi order a greater than one. For every admitted round, either a constant debit v bounds the conditional divergence by av, or the laws satisfy a compensated likelihood moment bound at r=a−1. In each case cumulative debits stay within ρ almost surely under the first law. Then the Rényi divergence of the first complete masked law from the second at this order is at most aρ.
-- source:
--   Supporting generalization of Rogers et al., https://arxiv.org/pdf/2306.13824, Theorem 6, proof of Equation (5). Applies to general predictable gates and the complete masked transcript.

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem masked_renyi {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P : Process X R Y)
    (A : RequestStrategy R Y) (x x' : X) (c : Charge R Y) (g : Gate R Y)
    (ρ a : ℝ) (hr : 0 ≤ ρ) (ha : 1 < a)
    (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hs : ∀ n w, allowed g n w →
      let h := context n w
      let U := (P.rule n h).law x
      let V := (P.rule n h).law x'
      let e := c.val n h
      (∃ v, ZCDPtoGDP.Sharp.renyiDiv a U V ≤ ((v*a : ℝ) : EReal) ∧
        (∀ y, e y = v) ∧ paid c n w + v ≤ ρ) ∨
      (U ≪ V ∧ (∀ᵐ y ∂U, paid c n w + e y ≤ ρ) ∧
        (∫⁻ y, (U.rnDeriv V y)^(a-1) *
          ENNReal.ofReal (Real.exp (-((a-1)*((a-1)+1)*e y))) ∂U) ≤ 1)) :
    ZCDPtoGDP.Sharp.renyiDiv a (output P A g x) (output P A g x') ≤ ((ρ*a : ℝ) : EReal) := by sorry

end ExPostPrivacy
