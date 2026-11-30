-- Prove2me | Theorems.hex_80.hex_48.Thm_AvramDividend_Classical_avram_a07_lsc_ordered_time_mark_vector_independence
-- name    : AvramDividend.Classical.avram_a07_lsc_ordered_time_mark_vector_independence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:42:00.793465+00:00
-- url     : https://prove2.me/theorems/80480dbe-7c48-453a-b14b-bb43f2806027
-- title:
--   Original marked count vectors on successive deterministic intervals are independent
-- statement:
--   Each past prefix of marked count vectors is measurable at the next interval start. Apply the original-space future marked vector independence and the chronological prefix theorem. No finite intensity assumption is required.
-- source:
--   Original Avram intrinsic marked counts and Mathlib independent product laws.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_ordered_time_mark_vector_independence
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (n m : ℕ) (a : ℕ → ℝ≥0) (ha : Monotone a)
    (B : Fin m → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    iIndepFun (fun i : Fin n => fun ω j => NX ω (Ioc (a i.val) (a (i.val+1)) ×ˢ B j)) P := by sorry
