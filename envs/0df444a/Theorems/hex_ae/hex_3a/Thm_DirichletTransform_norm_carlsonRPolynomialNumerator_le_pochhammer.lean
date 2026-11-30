-- Prove2me | Theorems.hex_ae.hex_3a.Thm_DirichletTransform_norm_carlsonRPolynomialNumerator_le_pochhammer
-- name    : DirichletTransform.norm_carlsonRPolynomialNumerator_le_pochhammer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:29.921403+00:00
-- url     : https://prove2.me/theorems/ae3a52d0-e783-4cf5-8c00-fff84fe92421
-- title:
--   Dirichlet Transform: norm carlson RPolynomial Numerator le pochhammer
-- statement:
--   Carlson 6.2-7(24), with independent nonnegative bounds for the parameter norms.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean#L30-L63
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean#L30-L63

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.norm_carlsonRPolynomialNumerator_le_pochhammer (n : ℕ) (b z : ι → ℂ)
    {B : ι → ℝ} (hb : ∀ i, ‖b i‖ ≤ B i)
    {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖carlsonRPolynomialNumerator n b z‖ ≤
      (ascPochhammer ℝ n).eval (∑ i, B i) * r ^ n := by sorry
