-- Prove2me | Theorems.hex_a6.hex_bc.Thm_stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
-- name    : stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:34:12.258157+00:00
-- url     : https://prove2.me/theorems/a6bc30ba-768d-5f9c-959a-a723a2f9f51b
-- title:
--   Positive-height jump counts are measurable tests of raw stopped bivariate paths
-- statement:
--   A monotone stopped bivariate path with right-continuous coordinates has a count of jump marks in any prescribed measurable set of ages and strictly positive heights. This count is the restriction of a measurable test on the raw coordinate space. Values at the cemetery are excluded.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5(i)

import Mathlib
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Classical

theorem stoppedBivariatePositiveHeightCountsAdmitRawMeasurableTestV1
    (d q : ℕ → NNReal)
    (hd : ∀ a b : NNReal, a < b → ∃ n, a < d n ∧ d n < b)
    (hq : ∀ a b : NNReal, a < b → ∃ n, a < q n ∧ q n < b)
    (h : NNReal) (At Ah : Set NNReal) (hAt : MeasurableSet At) (hAh : MeasurableSet Ah)
    (hpos : ∀ z ∈ Ah, 0 < z) :
    ∃ test : (NNReal → WithTop NNReal × WithTop NNReal) → ENNReal, Measurable test ∧
      ∀ (p : NNReal → WithTop NNReal × WithTop NNReal),
        Monotone (fun s => (p s).1) → Monotone (fun s => (p s).2) →
        (∀ s, (p s).1 = ⨅ r : NNReal, if s < r then (p r).1 else ⊤) →
        (∀ s, (p s).2 = ⨅ r : NNReal, if s < r then (p r).2 else ⊤) →
        let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
        let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
        test p = tsum (fun s : NNReal =>
          if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
            (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
            (p s).2.untopD 0 - (yl s).untopD 0 ∈ Ah then (1:ENNReal) else 0) := by sorry
