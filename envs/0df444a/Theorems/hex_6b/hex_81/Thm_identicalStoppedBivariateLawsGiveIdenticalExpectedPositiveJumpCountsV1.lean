-- Prove2me | Theorems.hex_6b.hex_81.Thm_identicalStoppedBivariateLawsGiveIdenticalExpectedPositiveJumpCountsV1
-- name    : identicalStoppedBivariateLawsGiveIdenticalExpectedPositiveJumpCountsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:55:22.37702+00:00
-- url     : https://prove2.me/theorems/6b8139d0-1f88-5ce1-a269-27b50635c8e4
-- title:
--   Identical stopped bivariate path laws have identical expected positive-height counts
-- statement:
--   Matching raw stopped bivariate path laws give the same expected number of selected positive-height jumps over a deterministic finite ladder-time horizon, including when the expected number is infinite. The monotone right-continuity conditions only need to hold almost surely.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib
import Theorems.hex_a6.hex_bc.Thm_stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Classical

theorem identicalStoppedBivariateLawsGiveIdenticalExpectedPositiveJumpCountsV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (A : Ω → NNReal → WithTop NNReal × WithTop NNReal)
    (B : Γ → NNReal → WithTop NNReal × WithTop NNReal)
    (hA : AEMeasurable A P) (hB : AEMeasurable B Q)
    (hLaw : P.map A = Q.map B)
    (h : NNReal) (At Ah : Set NNReal) (ht : MeasurableSet At) (hh : MeasurableSet Ah)
    (hpos : ∀ z ∈ Ah, 0 < z)
    (hAV : ∀ᵐ w ∂P, Monotone (fun t => (A w t).1) ∧ Monotone (fun t => (A w t).2) ∧
      (∀ s, (A w s).1 = ⨅ r : NNReal, if s < r then (A w r).1 else ⊤) ∧
      (∀ s, (A w s).2 = ⨅ r : NNReal, if s < r then (A w r).2 else ⊤))
    (hBV : ∀ᵐ w ∂Q, Monotone (fun t => (B w t).1) ∧ Monotone (fun t => (B w t).2) ∧
      (∀ s, (B w s).1 = ⨅ r : NNReal, if s < r then (B w r).1 else ⊤) ∧
      (∀ s, (B w s).2 = ⨅ r : NNReal, if s < r then (B w r).2 else ⊤)) :
    let count (p : NNReal → WithTop NNReal × WithTop NNReal) :=
      let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
      let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
      tsum (fun s : NNReal =>
        if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
          (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
          (p s).2.untopD 0 - (yl s).untopD 0 ∈ Ah then (1:ENNReal) else 0)
    (∫⁻ w, count (A w) ∂P) = ∫⁻ w, count (B w) ∂Q := by
  sorry
