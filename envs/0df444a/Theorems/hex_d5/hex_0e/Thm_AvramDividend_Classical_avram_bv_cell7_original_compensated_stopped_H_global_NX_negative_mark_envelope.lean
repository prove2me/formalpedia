-- Prove2me | Theorems.hex_d5.hex_0e.Thm_AvramDividend_Classical_avram_bv_cell7_original_compensated_stopped_H_global_NX_negative_mark_envelope
-- name    : AvramDividend.Classical.avram_bv_cell7_original_compensated_stopped_H_global_NX_negative_mark_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T19:01:35.143749+00:00
-- url     : https://prove2.me/theorems/d50e0cdb-baff-49f8-9ff2-935a9bca7d8b
-- title:
--   Full original compensated stopped H kernel controlled by actual negative jump marks
-- statement:
--   The exact discounted H kernel of the original Lévy and admissible dividend process on the same stopped physical ruin/horizon clock is bounded pointwise for every mark by a uniform constant times max(-z,0). The theorem uses the already published exact H-to-physical C1 source identity and the compact-band C1 negative-mark estimate, including the original E gate, positive clock and last ruin contact. It supplies the specific majorisation required to prove Integrable(H NX) via BV negative-jump summability, without an assumed source identity or surrogate process.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_7f.hex_e5.Thm_AvramDividend_Classical_avram_bv_cell7_original_compensator_H_exact_same_physical_C1_negative_mark_kernel
import Theorems.hex_92.hex_28.Thm_AvramDividend_Classical_avram_bv_cell7_original_discounted_compact_C1_negative_mark_absolute_envelope

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_bv_cell7_original_compensated_stopped_H_global_NX_negative_mark_envelope
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (w : ℝ → ℝ)
    (q a b L R : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hab : a ≤ b) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hLip : ∀ u ∈ Icc (a / 2) b, ∀ v ∈ Icc (a / 2) b,
      |w u - w v| ≤ L * |u - v|)
    (hWbound : ∀ v : ℝ, v ≤ b → |w v| ≤ R)
    (T : ℝ≥0) (ω : Ω) :
    let τ : Ω → ℝ≥0 := fun η =>
      (min (ruinTime X x D η) (T : ℝ≥0∞)).toNNReal
    let E : Set (ℝ≥0 × Ω) := {p |
      (p.1 : ℝ≥0∞) ≤ (τ p.2 : ℝ≥0∞) ∧
      Function.leftLim
        (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc a b}
    let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      if p.1 ∈ E ∧ p.2 < 0 then
        Real.exp (-(q * (p.1.1 : ℝ))) *
          (w (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2)
            p.1.1 + p.2) -
           w (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2)
            p.1.1))
      else 0
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0
    ∀ p : ℝ≥0 × ℝ,
      |H ((p.1, ω), p.2)| ≤ (L + 4 * R / a) * max (-p.2) 0 := by sorry
