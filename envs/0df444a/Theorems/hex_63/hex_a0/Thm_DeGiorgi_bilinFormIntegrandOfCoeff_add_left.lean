-- Prove2me | Theorems.hex_63.hex_a0.Thm_DeGiorgi_bilinFormIntegrandOfCoeff_add_left
-- name    : DeGiorgi.bilinFormIntegrandOfCoeff_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:26.753432+00:00
-- url     : https://prove2.me/theorems/63a04b7e-71a1-5347-bf1f-32599d27a0e0
-- title:
--   De Giorgi: bilin Form Integrand Of Coeff add left
-- statement:
--   The bilinear-form integrand is additive in the left slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L226-L240
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L226-L240

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.bilinFormIntegrandOfCoeff_add_left
    {Ω : Set E} {u₁ u₂ v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu₁ : MemW1pWitness 2 u₁ Ω)
    (hu₂ : MemW1pWitness 2 u₂ Ω)
    (hv : MemW1pWitness 2 v Ω) :
    bilinFormIntegrandOfCoeff A (hu₁.add hu₂) hv =
      fun x => bilinFormIntegrandOfCoeff A hu₁ hv x + bilinFormIntegrandOfCoeff A hu₂ hv x := by sorry
