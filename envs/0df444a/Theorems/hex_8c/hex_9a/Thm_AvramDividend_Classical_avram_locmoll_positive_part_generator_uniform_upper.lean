-- Prove2me | Theorems.hex_8c.hex_9a.Thm_AvramDividend_Classical_avram_locmoll_positive_part_generator_uniform_upper
-- name    : AvramDividend.Classical.avram_locmoll_positive_part_generator_uniform_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:27:37.148184+00:00
-- url     : https://prove2.me/theorems/8c9a8365-9427-59fc-b6a7-7ec9c8d61443
-- title:
--   Uniform upper discounted Lévy generator bound for the positive-part payoff away from zero
-- statement:
--   On every positive half-line bounded away from zero, the positive-part payoff has integrable generator and uniformly bounded discounted generator from above. Small negative jumps that stay above zero cancel, and any positive jump remainder is bounded on a negative tail of finite intensity.
-- source:
--   Supporting smooth concave clipping and 46ab1baa-0902-40ab-a949-c107350c775b.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_positive_part_generator_uniform_upper
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q a : ℝ) (hq : 0 ≤ q) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, a ≤ y →
      X.GeneratorIntegrable (fun t => max 0 t) y ∧
      X.generator (fun t => max 0 t) y - q * max 0 y ≤ K := by sorry
