-- Prove2me | Theorems.hex_9c.hex_80.Thm_AvramDividend_Classical_avram_a07_lsc_separated_mark_occupancy_independent
-- name    : AvramDividend.Classical.avram_a07_lsc_separated_mark_occupancy_independent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:46:02.801992+00:00
-- url     : https://prove2.me/theorems/9c80ab25-1f2a-59f5-a9fa-ee4c09cb82d4
-- title:
--   Independent separated-mark occupancy indicators on one time interval
-- statement:
--   Independence of occupancy indicators on disjoint separated negative mark sets in a single deterministic time interval follows from the exact Poisson void law for every finite union. Push forward the time-restricted intrinsic measure to mark space, then use the proved union-void independence theorem.
-- source:
--   Same-space intrinsic separated-band Poisson law and finite union void independence.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_separated_mark_occupancy_independent
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (m j : ℕ) (B : Fin m → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hSep : ∀ i, B i ⊆ Iic (-(1 / ((j : ℝ) + 1))))
    (hDisj : Pairwise fun i k => Disjoint (B i) (B k)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    iIndepFun (fun i ω => if NX ω (Ioc s t ×ˢ B i) = 0 then (0 : ℕ) else 1) P := by sorry
