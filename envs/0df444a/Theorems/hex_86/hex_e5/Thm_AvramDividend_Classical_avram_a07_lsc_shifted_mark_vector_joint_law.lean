-- Prove2me | Theorems.hex_86.hex_e5.Thm_AvramDividend_Classical_avram_a07_lsc_shifted_mark_vector_joint_law
-- name    : AvramDividend.Classical.avram_a07_lsc_shifted_mark_vector_joint_law
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T15:34:33.303305+00:00
-- url     : https://prove2.me/theorems/86e563a5-fa42-5653-91f7-3d4fceec151d
-- title:
--   Joint stationarity of finite intrinsic mark count vectors
-- statement:
--   All finite vectors of intrinsic marked jump counts on a deterministic interval have a joint law invariant under deterministic time translation. Use common measurable path extractors and stationarity of the whole shifted Lévy increment path.
-- source:
--   Original intrinsic jump transport and stationary future increment path law.

import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Filter Set Topology ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_shifted_mark_vector_joint_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (NX : Ω → Measure (ℝ≥0 × ℝ))
    (hNX : ∀ ω, NX ω =
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))))
    (s T : ℝ≥0) (m : ℕ) (B : Fin m → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    Measure.map (fun ω : Ω => fun i : Fin m => NX ω (Ioc s (s + T) ×ˢ B i)) P =
    Measure.map (fun ω : Ω => fun i : Fin m => NX ω (Ioc 0 T ×ˢ B i)) P := by sorry
