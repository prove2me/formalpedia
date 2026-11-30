-- Prove2me | Theorems.hex_c5.hex_cf.Thm_DirichletTransform_carlsonRPolynomialNumerator_single
-- name    : DirichletTransform.carlsonRPolynomialNumerator_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:02.021165+00:00
-- url     : https://prove2.me/theorems/c5cf039c-d322-41e4-ad8b-952534477cd4
-- title:
--   Dirichlet Transform: carlson RPolynomial Numerator single
-- statement:
--   A numerator with just one nonzero node is a single Pochhammer symbol.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L70-L98
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean#L70-L98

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

theorem DirichletTransform.carlsonRPolynomialNumerator_single (n : ℕ) (i : ι) (b : ι → ℂ) (w : ℂ) :
    carlsonRPolynomialNumerator n b (Pi.single i w) =
      (ascPochhammer ℂ n).eval (b i) * w ^ n := by sorry
