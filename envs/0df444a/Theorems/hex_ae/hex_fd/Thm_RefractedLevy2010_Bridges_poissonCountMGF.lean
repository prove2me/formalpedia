-- Prove2me | Theorems.hex_ae.hex_fd.Thm_RefractedLevy2010_Bridges_poissonCountMGF
-- name    : RefractedLevy2010.Bridges.poissonCountMGF
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:18:43.86008+00:00
-- url     : https://prove2.me/theorems/aefdacd2-8358-572c-820e-36086acbc30e
-- title:
--   Exact all-real exponential moments of a Poisson count
-- statement:
--   Exact all-real exponential moments of a Poisson count.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonCountMGF (a : ℝ≥0) (w : ℝ) :
    Integrable (fun n : ℕ => Real.exp (w*n)) (poissonMeasure a) ∧
    (∫ n : ℕ,Real.exp (w*n) ∂poissonMeasure a)=Real.exp ((a:ℝ)*(Real.exp w-1))  := by sorry
