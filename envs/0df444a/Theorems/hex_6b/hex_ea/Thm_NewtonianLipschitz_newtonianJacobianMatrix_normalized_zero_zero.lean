-- Prove2me | Theorems.hex_6b.hex_ea.Thm_NewtonianLipschitz_newtonianJacobianMatrix_normalized_zero_zero
-- name    : NewtonianLipschitz.newtonianJacobianMatrix_normalized_zero_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T03:32:27.175094+00:00
-- url     : https://prove2.me/theorems/6bea1d61-ffcd-4230-b0e5-de2dc0133318
-- title:
--   Newtonian Lipschitz: newtonian Jacobian Matrix normalized zero zero
-- statement:
--   Exact diagonal entry of the maximal-coordinate row.
--
--   Source: https://github.com/alexodas/NewtonianLipschitzOptimality/blob/74f12a8510a4b0087b56f2b309e6ad99fbd26420/NewtonianLipschitz/JacobianMatrix.lean#L148-L155
-- source:
--   https://github.com/alexodas/NewtonianLipschitzOptimality/blob/74f12a8510a4b0087b56f2b309e6ad99fbd26420/NewtonianLipschitz/JacobianMatrix.lean#L148-L155

module
public import Definitions.hex_77.hex_39.Def_NewtonianLipschitz_Derivative
public import Definitions.hex_bc.hex_a1.Def_NewtonianLipschitz_JacobianRows
public import Definitions.hex_e7.hex_e8.Def_NewtonianLipschitz_JacobianMatrix
set_option autoImplicit true
@[expose] public section
public section
open Matrix WithLp
open scoped NNReal Topology InnerProductSpace
open NewtonianLipschitz

theorem NewtonianLipschitz.newtonianJacobianMatrix_normalized_zero_zero
    (μ u v : ℝ) :
    newtonianJacobianMatrix μ (normalizedVector u v) 0 0 =
      (μ / euclideanRadius (normalizedVector u v) ^ 5) *
        (2 - u ^ 2 - v ^ 2) := by sorry
