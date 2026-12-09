-- Prove2me | Theorems.hex_98.hex_88.Thm_AgnGaussTomo_local_refinement_geometry
-- name    : AgnGaussTomo.local_refinement_geometry
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-09T01:47:13.336094+00:00
-- url     : https://prove2.me/theorems/98880aa1-87dd-5072-b92d-a18b8b3c55db
-- title:
--   Stationary near-vacuum Gaussian optimizer and uniform Hessian control on one ball
-- statement:
--   There are dimension-independent constants $R, \gamma>0$ such that a state within trace distance $\gamma$ of the vacuum has a local Bargmann objective with an interior stationary minimizer in the ball of radius $R/4$. On the whole ball of radius $R$ the gradient is differentiable and its derivative differs from twice the identity by at most one in operator norm. These guarantees on a common neighborhood allow a finite-sample inexact gradient iteration to use one chart throughout.
-- source:
--   Proposition 3.9 and its proof in Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810. Reuses its verified public Lean certificate and records the operator-norm estimates at the same radius as the minimizer.

import Mathlib
import Definitions.hex_63.hex_e9.Def_AgnGaussTomo_fobj
import Definitions.hex_4a.hex_90.Def_AgnGaussTomo_vacuum
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace AgnGaussTomo
theorem local_refinement_geometry :
    ∃ (R γ : ℝ), 0<R ∧ R<1/16 ∧ 0<γ ∧
      ∀ (n : ℕ) (ρ : State (Occupation (Fin n))),
        BosonicLearn.traceDist ρ.coefficients (vacuum n) ≤ ENNReal.ofReal γ →
        (∀ x : Pspace n, ‖x‖ ≤ R → DifferentiableAt ℝ (fobj ρ.coefficients) x) ∧
        (∀ x : Pspace n, ‖x‖ ≤ R → DifferentiableAt ℝ (gradient (fobj ρ.coefficients)) x) ∧
        (∀ x : Pspace n, ‖x‖ ≤ R → ‖fderiv ℝ (gradient (fobj ρ.coefficients)) x -
          (2:ℝ) • ContinuousLinearMap.id ℝ (Pspace n)‖ ≤ 1) ∧
        ∃ x : Pspace n, ‖x‖ ≤ R/4 ∧ gradient (fobj ρ.coefficients) x = 0 ∧
          IsMinOn (fobj ρ.coefficients) (Metric.closedBall 0 R) x := by sorry
end AgnGaussTomo
