-- Prove2me | Theorems.hex_7f.hex_8d.Thm_P2M_DeGiorgi_dirichletProblem_exists_of_divergenceData__4bd64eb41f47
-- name    : P2M_DeGiorgi_dirichletProblem_exists_of_divergenceData__4bd64eb41f47
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:42.784465+00:00
-- url     : https://prove2.me/theorems/7f8d57ca-68c1-5070-89dd-5cc67250ac7e
-- title:
--   P2 M De Giorgi dirichlet Problem exists of divergence Data  4bd64eb41f47: P2 M De Giorgi dirichlet Problem exists of divergence Data  4bd64eb41f47
-- statement:
--   Dirichlet existence theorem stated using the weak-solution predicate.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean#L1089-L1099
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean#L1089-L1099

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

theorem P2M_DeGiorgi_dirichletProblem_exists_of_divergenceData__4bd64eb41f47
    {Ω : Set E}
    (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    {u₀ : E → ℝ} (hu₀ : MemW1p 2 u₀ Ω)
    {F : E → E} (hF : MemLp F 2 (volume.restrict Ω)) :
    ∃ u : E → ℝ, IsDirichletWeakSolutionOfDivergenceData A u₀ F u := by sorry

alias «DeGiorgi».«dirichletProblem_exists_of_divergenceData'» := P2M_DeGiorgi_dirichletProblem_exists_of_divergenceData__4bd64eb41f47
