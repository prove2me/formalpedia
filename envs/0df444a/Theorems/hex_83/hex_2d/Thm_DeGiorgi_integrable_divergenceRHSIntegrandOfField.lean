-- Prove2me | Theorems.hex_83.hex_2d.Thm_DeGiorgi_integrable_divergenceRHSIntegrandOfField
-- name    : DeGiorgi.integrable_divergenceRHSIntegrandOfField
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:27.682941+00:00
-- url     : https://prove2.me/theorems/832d63fc-126b-548e-94ad-f0735065cd86
-- title:
--   De Giorgi: integrable divergence RHSIntegrand Of Field
-- statement:
--   The divergence-form RHS integrand is integrable on `Ω`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L375-L391
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L375-L391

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

theorem DeGiorgi.integrable_divergenceRHSIntegrandOfField
    {Ω : Set E} {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {v : E → ℝ} (hv : MemW1pWitness 2 v Ω) :
    Integrable (divergenceRHSIntegrandOfField F hv) (volume.restrict Ω) := by sorry
