-- Prove2me | Theorems.hex_69.hex_bf.Thm_DeGiorgi_divergenceRHSOfField_bound
-- name    : DeGiorgi.divergenceRHSOfField_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:28.597783+00:00
-- url     : https://prove2.me/theorems/69bfff67-c409-5a79-8f19-59bb6063501a
-- title:
--   De Giorgi: divergence RHSOf Field bound
-- statement:
--   The divergence-form RHS is bounded with respect to the `L²` gradient
--   seminorm.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L395-L434
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L395-L434

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.divergenceRHSOfField_bound
    {Ω : Set E} {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {v : E → ℝ} (hv : MemW1pWitness 2 v Ω) :
    |divergenceRHSOfField F hv| ≤
      (∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by sorry
