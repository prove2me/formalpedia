-- Prove2me | Theorems.hex_4d.hex_4e.Thm_Kyprianou_Ch10_LampertiRepair_original_spliced_trace_has_both_seam_limits
-- name    : Kyprianou.Ch10.LampertiRepair.original_spliced_trace_has_both_seam_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:51:26.166685+00:00
-- url     : https://prove2.me/theorems/4d4ead7f-3729-5d96-ad9c-e08feef411d1
-- title:
--   Transfer both actual original left seams from the whole killed law
-- statement:
--   Transport the zero seam, join its actual regular path, then transport the external left seam.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_spliced_trace_has_both_seam_limits {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (R : Measure D)
    (F : Ω → ℝ≥0 → ℝ × ℝ) (G : D → ℝ≥0 → ℝ × ℝ)
    (hF : AEMeasurable F P) (hG : AEMeasurable G R) (hLaw : P.map F = R.map G)
    (bad cem : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞) (hb : Measurable bad) (hc : Measurable cem)
    (seam : (ℝ≥0 → ℝ × ℝ) → ℝ) (hm : Measurable seam)
    (u : Ω → ℝ≥0∞) (Z : Ω → Bool) (f g : Ω → ℝ≥0 → ℝ)
    (hGeom : ∀ᵐ w ∂P,
      bad (F w) = u w ∧
      (Z w = false → cem (F w) = u w) ∧ u w ≤ cem (F w) ∧
      (Z w = true → u w ≠ ⊤ → 0 < u w ∧ u w < cem (F w)) ∧
      0 < cem (F w) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < cem (F w) →
        (F w t).1 = if Z w = true ∧ u w ≤ (t : ℝ≥0∞) then g w (t-(u w).toNNReal) else f w t)
    (hLocal : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < u w → ContinuousWithinAt (f w) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (g w) (Ici t) t) ∧ (g w 0 = 0) ∧
      ∃ (lf lg : ℝ≥0 → ℝ),
        (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < u w →
          Tendsto (f w) (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ f w t) ∧
        ∀ t : ℝ≥0, 0 < t → Tendsto (g w) (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g w t)
    (hRefOrder : ∀ w : D, bad (G w) ≤ cem (G w))
    (hReferenceRight : ∀ᵐ w ∂R, ∀ t : ℝ≥0, (t : ℝ≥0∞) < cem (G w) →
      ContinuousWithinAt (fun s => (G w s).1) (Ici t) t)
    (hReferenceZero : ∀ᵐ w ∂R, 0 < bad (G w) → bad (G w) < cem (G w) →
      Tendsto (fun s => (G w s).1) (𝓝[<] (bad (G w)).toNNReal) (𝓝 0))
    (hReferenceCem : ∀ᵐ w ∂R, 0 < cem (G w) → cem (G w) ≠ ⊤ →
      Tendsto (fun s => (G w s).1) (𝓝[<] (cem (G w)).toNNReal) (𝓝 (seam (G w)))) :
    ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < cem (F w) → ContinuousWithinAt (fun s => (F w s).1) (Ici t) t) ∧
      (∃ ℓ : ℝ≥0 → ℝ, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < cem (F w) →
        Tendsto (fun s => (F w s).1) (𝓝[<] t) (𝓝 (ℓ t)) ∧ ℓ t ≤ (F w t).1) ∧
      (cem (F w) ≠ ⊤ →
        Tendsto (fun s => (F w s).1) (𝓝[<] (cem (F w)).toNNReal) (𝓝 (seam (F w)))) := by
  sorry
