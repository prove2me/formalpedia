-- Prove2me | Theorems.hex_72.hex_5b.Thm_DeGiorgi_dirichletProblem_wellPosed_of_divergenceData
-- name    : DeGiorgi.dirichletProblem_wellPosed_of_divergenceData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:06:18.76496+00:00
-- url     : https://prove2.me/theorems/725b8e09-73b1-559f-ab2f-61eeb83744f2
-- title:
--   De Giorgi: dirichlet Problem well Posed of divergence Data
-- statement:
--   Packaged existence and uniqueness for the inhomogeneous Dirichlet problem.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean#L1222-L1236
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean#L1222-L1236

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

theorem DeGiorgi.dirichletProblem_wellPosed_of_divergenceData
    {Ω : Set E}
    (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    {u₀ : E → ℝ} (hu₀ : MemW1p 2 u₀ Ω)
    {F : E → E} (hF : MemLp F 2 (volume.restrict Ω)) :
    ∃ u : E → ℝ,
      IsDirichletWeakSolutionOfDivergenceData A u₀ F u ∧
      ∀ v : E → ℝ, IsDirichletWeakSolutionOfDivergenceData A u₀ F v →
        u =ᵐ[volume.restrict Ω] v := by sorry
