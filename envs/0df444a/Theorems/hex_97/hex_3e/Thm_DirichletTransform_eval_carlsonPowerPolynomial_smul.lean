-- Prove2me | Theorems.hex_97.hex_3e.Thm_DirichletTransform_eval_carlsonPowerPolynomial_smul
-- name    : DirichletTransform.eval_carlsonPowerPolynomial_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:24.047297+00:00
-- url     : https://prove2.me/theorems/973e0864-9304-55aa-9018-388e7d137fd5
-- title:
--   Dirichlet Transform: eval carlson Power Polynomial smul
-- statement:
--   Scaling all Carlson variables scales their degree-`n` polynomial kernel by `a ^ n`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L26-L30
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L26-L30

module
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.eval_carlsonPowerPolynomial_smul (n : ℕ) (a : ℂ) (z x : ι → ℂ) :
    (carlsonPowerPolynomial n (fun i ↦ a * z i)).eval x =
      a ^ n * (carlsonPowerPolynomial n z).eval x := by sorry
