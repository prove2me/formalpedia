-- Prove2me | Theorems.hex_9e.hex_b2.Thm_DeGiorgi_divergenceRHSIntegrandOfField_smul
-- name    : DeGiorgi.divergenceRHSIntegrandOfField_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:44.267633+00:00
-- url     : https://prove2.me/theorems/9eb2d106-1704-51ac-9524-da72ea0ec21f
-- title:
--   De Giorgi: divergence RHSIntegrand Of Field smul
-- statement:
--   The divergence-form RHS integrand is homogeneous in the test slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L467-L473
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L467-L473

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.divergenceRHSIntegrandOfField_smul
    {Ω : Set E} {F : E → E} (c : ℝ) {v : E → ℝ}
    (hv : MemW1pWitness 2 v Ω) :
    divergenceRHSIntegrandOfField F (hv.smul c) =
      fun x => c * divergenceRHSIntegrandOfField F hv x := by sorry
