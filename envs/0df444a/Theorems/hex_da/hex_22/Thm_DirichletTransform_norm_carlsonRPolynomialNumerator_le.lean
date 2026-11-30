-- Prove2me | Theorems.hex_da.hex_22.Thm_DirichletTransform_norm_carlsonRPolynomialNumerator_le
-- name    : DirichletTransform.norm_carlsonRPolynomialNumerator_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:31:21.228055+00:00
-- url     : https://prove2.me/theorems/da22facd-9154-5792-b1f2-d835fb1f3388
-- title:
--   Dirichlet Transform: norm carlson RPolynomial Numerator le
-- statement:
--   The Dirichlet Transform construction uses the norm carlson RPolynomial Numerator le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean#L34-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean#L34-L118

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.norm_carlsonRPolynomialNumerator_le (n : ℕ) (b z : ι → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) :
    ‖carlsonRPolynomialNumerator n b z‖ ≤
      (B + n) ^ n * (∑ i, ‖z i‖) ^ n := by sorry
