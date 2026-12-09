-- Prove2me | Theorems.hex_ab.hex_56.Thm_Noba2021_Bridges_nestedBandWorkloadComparison
-- name    : Noba2021.Bridges.nestedBandWorkloadComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:13:41.438221+00:00
-- url     : https://prove2.me/theorems/ab560d26-7778-5e0a-9614-ae304e36a19b
-- title:
--   Workload gap for nested bands
-- statement:
--   With the same input, reflected workloads for nested bands are ordered and their gap is bounded by the difference in widths.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_db.hex_bc.Thm_Noba2021_Bridges_orderedBandPathComparison
import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.nestedBandWorkloadComparison (Y : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (hL₁ : L₁ c = 0) (hR₁ : R₁ c = 0) (hL₂ : L₂ c = 0) (hR₂ : R₂ c = 0)
    (h1 : ∀ t, Y t - L₁ t + R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Y t - L₂ t + R₂ t ∈ Icc 0 b)
    (hUs : L₁.measure {t | Y t - L₁ t + R₁ t < a} = 0)
    (hUq : L₂.measure {t | Y t - L₂ t + R₂ t < b} = 0)
    (hLs : R₁.measure {t | 0 < Y t - L₁ t + R₁ t} = 0)
    (hLq : R₂.measure {t | 0 < Y t - L₂ t + R₂ t} = 0) :
    ∀ t ≥ c, 0 ≤ (Y t - L₂ t + R₂ t) - (Y t - L₁ t + R₁ t) ∧
      (Y t - L₂ t + R₂ t) - (Y t - L₁ t + R₁ t) ≤ b-a := by sorry
