-- Prove2me | Theorems.hex_b0.hex_bc.Thm_DirichletTransform_exists_carlsonR_center
-- name    : DirichletTransform.exists_carlsonR_center
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:36:45.028735+00:00
-- url     : https://prove2.me/theorems/b0bc31aa-8521-5d7c-98f6-ec54182d6e84
-- title:
--   Dirichlet Transform: exists carlson R center
-- statement:
--   A finite right-half-plane node vector lies in a disk centered on the positive
--   real axis whose open disk is contained in the right half-plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ZeroParameter.lean#L27-L43
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ZeroParameter.lean#L27-L43

module
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_carlsonR_center {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    ∃ A : ℝ, 0 < A ∧ ‖fun i => z i - (A : ℂ)‖ < A := by sorry
