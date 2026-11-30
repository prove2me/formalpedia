-- Prove2me | Theorems.hex_d3.hex_d5.Thm_Lean4LPD_PauliString_rot_toMatrix_neg_eq_exp
-- name    : Lean4LPD.PauliString.rot_toMatrix_neg_eq_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:11:06.892672+00:00
-- url     : https://prove2.me/theorems/d3d55192-ea44-4fb6-a07d-1055be226fb4
-- title:
--   Pauli String: rot to Matrix neg eq exp
-- statement:
--   The negative-angle rotation of a Hermitian Pauli matrix is the exponential with the negative
--   sign, `exp ((-I * (θ/2)) • toMatrix G)`: the factor standing on the right of the conjugation in
--   `apd:eq:pauli_rotation_branch`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LowWeightPauliDynamics/RotationExp.lean#L151-L154
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LowWeightPauliDynamics/RotationExp.lean#L151-L154

module
public import Mathlib.Topology.Instances.Matrix
public import Definitions.hex_1a.hex_b2.Def_LeanPool_LowWeightPauliDynamics_Rotation
public import Definitions.hex_06.hex_56.Def_LeanPool_LowWeightPauliDynamics_Pauli_Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Definitions.hex_db.hex_80.Def_LeanPool_LowWeightPauliDynamics_RotationExp
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open scoped Nat
open Lean4LPD.PauliString
variable {n : ℕ} {G : PauliString n}

theorem Lean4LPD.PauliString.rot_toMatrix_neg_eq_exp (hG : IsSelfAdjoint G) (θ : ℝ) :
    rot (toMatrix G) (-θ) =
      NormedSpace.exp ((-Complex.I * (θ / 2 : ℝ)) • toMatrix G) := by sorry
