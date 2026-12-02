-- Prove2me | Theorems.hex_d3.hex_a3.Thm_DeGiorgi_aestronglyMeasurable_bilinFormIntegrandOfCoeff
-- name    : DeGiorgi.aestronglyMeasurable_bilinFormIntegrandOfCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:31.467391+00:00
-- url     : https://prove2.me/theorems/d3a371cf-783d-51ff-87e8-ab8a8a6155ac
-- title:
--   De Giorgi: aestrongly Measurable bilin Form Integrand Of Coeff
-- statement:
--   The bilinear-form integrand is a.e. strongly measurable on `Ω`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L37-L77
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L37-L77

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

theorem DeGiorgi.aestronglyMeasurable_bilinFormIntegrandOfCoeff
    {Ω : Set E} {u v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω) :
    AEStronglyMeasurable (bilinFormIntegrandOfCoeff A hu hv) (volume.restrict Ω) := by sorry
