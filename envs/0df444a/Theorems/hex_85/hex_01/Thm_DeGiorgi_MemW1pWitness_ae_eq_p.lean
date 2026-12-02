-- Prove2me | Theorems.hex_85.hex_01.Thm_DeGiorgi_MemW1pWitness_ae_eq_p
-- name    : DeGiorgi.MemW1pWitness.ae_eq_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:43:31.491089+00:00
-- url     : https://prove2.me/theorems/85018c49-cf72-59f2-a2e2-334fb645c657
-- title:
--   Mem W1p Witness: ae eq p
-- statement:
--   Weak gradients of the same `W^{1,p}` function agree a.e. on the source open
--   set.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L915-L931
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevSpace/Approximation.lean#L915-L931

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.MemW1pWitness.ae_eq_p
    {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ}
    (hw₁ hw₂ : MemW1pWitness (ENNReal.ofReal p) f Ω) :
    hw₁.weakGrad =ᵐ[volume.restrict Ω] hw₂.weakGrad := by sorry
