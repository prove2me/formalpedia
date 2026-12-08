-- Prove2me | Theorems.hex_6c.hex_ce.Thm_LoeffenRenaud2010_Bridges_infinite_marked_exposure_loss
-- name    : LoeffenRenaud2010.Bridges.infinite_marked_exposure_loss
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:47:51.36334+00:00
-- url     : https://prove2.me/theorems/6cce9123-e229-5610-bcb8-1a2d6d0c4c96
-- title:
--   Positive exposure to marks of infinite mean has infinite expected loss
-- statement:
--   Tonelli factors the compensated joint integral and a pathwise lower bound transfers its divergence.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.infinite_marked_exposure_loss {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (P : Measure γ)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (loss L : γ → ℝ≥0∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hpos : 0 < ∫⁻ a, f a ∂μ) (hinf : (∫⁻ b, g b ∂ν)=⊤)
    (hcomp : (∫⁻ w, L w ∂P) = ∫⁻ p, f p.1*g p.2 ∂(μ.prod ν))
    (hbound : L ≤ᵐ[P] loss) :
    (∫⁻ w, loss w ∂P)=⊤ := by
  sorry
