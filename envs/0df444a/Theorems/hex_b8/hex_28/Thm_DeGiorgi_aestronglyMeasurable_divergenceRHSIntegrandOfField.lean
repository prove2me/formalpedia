-- Prove2me | Theorems.hex_b8.hex_28.Thm_DeGiorgi_aestronglyMeasurable_divergenceRHSIntegrandOfField
-- name    : DeGiorgi.aestronglyMeasurable_divergenceRHSIntegrandOfField
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:43.172284+00:00
-- url     : https://prove2.me/theorems/b828bbf6-179a-54b3-a7bd-66efd8ea9e28
-- title:
--   De Giorgi: aestrongly Measurable divergence RHSIntegrand Of Field
-- statement:
--   The divergence-form RHS integrand is a.e. strongly measurable on `Ω`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L347-L372
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L347-L372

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
omit [NeZero d]

theorem DeGiorgi.aestronglyMeasurable_divergenceRHSIntegrandOfField
    {Ω : Set E} {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {v : E → ℝ} (hv : MemW1pWitness 2 v Ω) :
    AEStronglyMeasurable (divergenceRHSIntegrandOfField F hv) (volume.restrict Ω) := by sorry
