-- Prove2me | Theorems.hex_c8.hex_bd.Thm_DeGiorgi_bilinFormOfCoeff_smul_left
-- name    : DeGiorgi.bilinFormOfCoeff_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:50:06.416621+00:00
-- url     : https://prove2.me/theorems/c8bde7f9-dfa7-5774-8922-44351939e9a6
-- title:
--   De Giorgi: bilin Form Of Coeff smul left
-- statement:
--   The bilinear form is homogeneous in the left slot.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L276-L282
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/BilinearForm.lean#L276-L282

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

theorem DeGiorgi.bilinFormOfCoeff_smul_left
    {Ω : Set E} {u v : E → ℝ} (c : ℝ)
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hv : MemW1pWitness 2 v Ω) :
    bilinFormOfCoeff A (hu.smul c) hv = c * bilinFormOfCoeff A hu hv := by sorry
