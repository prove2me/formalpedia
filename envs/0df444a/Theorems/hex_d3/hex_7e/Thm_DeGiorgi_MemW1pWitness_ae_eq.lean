-- Prove2me | Theorems.hex_d3.hex_7e.Thm_DeGiorgi_MemW1pWitness_ae_eq
-- name    : DeGiorgi.MemW1pWitness.ae_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:43:32.340621+00:00
-- url     : https://prove2.me/theorems/d37eda6a-4d74-586d-a600-089343b1d877
-- title:
--   Mem W1p Witness: ae eq
-- statement:
--   Two `W^{1,2}` witnesses on an open set have a.e.-equal gradients.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L934-L950
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L934-L950

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
import Theorems.hex_58.hex_c3.Thm_DeGiorgi_HasWeakPartialDeriv_ae_eq

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.MemW1pWitness.ae_eq
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hw₁ hw₂ : MemW1pWitness 2 f Ω) :
    hw₁.weakGrad =ᵐ[volume.restrict Ω] hw₂.weakGrad := by sorry
