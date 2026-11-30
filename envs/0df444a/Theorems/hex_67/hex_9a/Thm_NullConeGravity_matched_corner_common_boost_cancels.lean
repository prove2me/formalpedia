-- Prove2me | Theorems.hex_67.hex_9a.Thm_NullConeGravity_matched_corner_common_boost_cancels
-- name    : NullConeGravity.matched_corner_common_boost_cancels
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T03:53:05.159863+00:00
-- url     : https://prove2.me/theorems/679af6a9-43b1-5ef8-90ee-f6cdc4bd6b74
-- title:
--   Null cone §3.6 — Cancellation of a common boost across a matched corner
-- statement:
--   On two copies of a corner, identify the measures by a measure-preserving equivalence and match the area-charge density almost everywhere. The integrated boost charges agree. With the opposite orientation signs, adding the same variation to both boost angles cancels in the paired potential, giving the integral of the matched charge density times the relative variation. The other components of the corner symplectic form are separate.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eqs. (3.42a), (3.43), (3.62), (3.66). https://arxiv.org/html/2611.34924v1#S3.E66

import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

theorem NullConeGravity.matched_corner_common_boost_cancels {L R : Type*} [MeasurableSpace L] [MeasurableSpace R]
    (μL : Measure L) (μR : Measure R) (Y : L ≃ᵐ R) (hY : MeasurePreserving Y μL μR)
    (κL : L → ℝ) (κR : R → ℝ) (matched : (fun y => κR (Y y)) =ᵐ[μL] κL)
    (charge : Integrable κL μL) (δL χ : L → ℝ) (δR : R → ℝ)
    (left : Integrable (fun y => κL y * δL y) μL)
    (right : Integrable (fun y => κL y * δR (Y y)) μL)
    (shift : Integrable (fun y => κL y * χ y) μL) :
    Integrable κR μR ∧
    (∫ z, κR z ∂μR) = (∫ y, κL y ∂μL) ∧
    (∫ z, κR z * (δR z + χ (Y.symm z)) ∂μR) -
      (∫ y, κL y * (δL y + χ y) ∂μL) =
      ∫ y, κL y * (δR (Y y) - δL y) ∂μL := by sorry
