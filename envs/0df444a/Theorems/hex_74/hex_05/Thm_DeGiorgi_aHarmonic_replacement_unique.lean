-- Prove2me | Theorems.hex_74.hex_05.Thm_DeGiorgi_aHarmonic_replacement_unique
-- name    : DeGiorgi.aHarmonic_replacement_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:06:04.459891+00:00
-- url     : https://prove2.me/theorems/7405a641-7651-5e52-8e97-a132800d4986
-- title:
--   De Giorgi: a Harmonic replacement unique
-- statement:
--   `A`-harmonic replacements are unique up to a.e. equality.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean#L1239-L1260
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean#L1239-L1260

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

theorem DeGiorgi.aHarmonic_replacement_unique
    {Ω : Set E} (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u h₁ h₂ : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1p 2 u Ω)
    (hh₁ : IsHomogeneousWeakSolution A h₁)
    (hdiff₁ : MemW01p 2 (fun x => h₁ x - u x) Ω)
    (hh₂ : IsHomogeneousWeakSolution A h₂)
    (hdiff₂ : MemW01p 2 (fun x => h₂ x - u x) Ω) :
    h₁ =ᵐ[volume.restrict Ω] h₂ := by sorry
