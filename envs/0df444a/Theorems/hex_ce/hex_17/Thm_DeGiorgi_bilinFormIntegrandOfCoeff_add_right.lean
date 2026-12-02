-- Prove2me | Theorems.hex_ce.hex_17.Thm_DeGiorgi_bilinFormIntegrandOfCoeff_add_right
-- name    : DeGiorgi.bilinFormIntegrandOfCoeff_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:26.771092+00:00
-- url     : https://prove2.me/theorems/ce173ac0-937c-513f-858d-470ced6de5e6
-- title:
--   De Giorgi: bilin Form Integrand Of Coeff add right
-- statement:
--   The bilinear-form integrand is additive in the right slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L285-L297
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L285-L297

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

theorem DeGiorgi.bilinFormIntegrandOfCoeff_add_right
    {Ω : Set E} {u v₁ v₂ : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hv₁ : MemW1pWitness 2 v₁ Ω)
    (hv₂ : MemW1pWitness 2 v₂ Ω) :
    bilinFormIntegrandOfCoeff A hu (hv₁.add hv₂) =
      fun x => bilinFormIntegrandOfCoeff A hu hv₁ x + bilinFormIntegrandOfCoeff A hu hv₂ x := by sorry
