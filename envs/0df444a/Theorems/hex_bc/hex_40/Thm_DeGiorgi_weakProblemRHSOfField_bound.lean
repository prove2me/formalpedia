-- Prove2me | Theorems.hex_bc.hex_40.Thm_DeGiorgi_weakProblemRHSOfField_bound
-- name    : DeGiorgi.weakProblemRHSOfField_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:51:32.999495+00:00
-- url     : https://prove2.me/theorems/bc40d66c-2439-55a7-90eb-a28729c92b3c
-- title:
--   De Giorgi: weak Problem RHSOf Field bound
-- statement:
--   The chosen raw-function RHS is bounded on `H₀¹(Ω)` with respect to the
--   `L²` gradient seminorm.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L531-L539
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L531-L539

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

theorem DeGiorgi.weakProblemRHSOfField_bound
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E}
    (hF : MemLp F 2 (volume.restrict Ω))
    (v : E → ℝ) (hv0 : MemH01 v Ω) (hv : MemW1pWitness 2 v Ω) :
    |weakProblemRHSOfField (Ω := Ω) F v| ≤
      (∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by sorry
