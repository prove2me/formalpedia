-- Prove2me | Theorems.hex_94.hex_41.Thm_DeGiorgi_weakProblemRHSOfField_eq_of_memH01
-- name    : DeGiorgi.weakProblemRHSOfField_eq_of_memH01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:49:44.749037+00:00
-- url     : https://prove2.me/theorems/9441e0c3-0591-511d-a6cf-aa2662c9e213
-- title:
--   De Giorgi: weak Problem RHSOf Field eq of mem H01
-- statement:
--   On `H₀¹(Ω)`, the raw-function RHS agrees with the witness-dependent
--   divergence-form functional.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L499-L527
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L499-L527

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

theorem DeGiorgi.weakProblemRHSOfField_eq_of_memH01
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E} {v : E → ℝ}
    (hv0 : MemH01 v Ω) (hv : MemW1pWitness 2 v Ω) :
    weakProblemRHSOfField (Ω := Ω) F v = divergenceRHSOfField F hv := by sorry
