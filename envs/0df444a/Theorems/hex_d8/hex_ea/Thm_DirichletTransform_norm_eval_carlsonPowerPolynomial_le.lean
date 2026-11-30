-- Prove2me | Theorems.hex_d8.hex_ea.Thm_DirichletTransform_norm_eval_carlsonPowerPolynomial_le
-- name    : DirichletTransform.norm_eval_carlsonPowerPolynomial_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:06.791059+00:00
-- url     : https://prove2.me/theorems/d8ea97ca-49ee-5169-9225-976b755410e8
-- title:
--   Dirichlet Transform: norm eval carlson Power Polynomial le
-- statement:
--   The power kernel represented by `carlsonPowerPolynomial` is uniformly bounded on the
--   standard simplex by the corresponding power of the sum of the variable norms.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean#L27-L32
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean#L27-L32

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

theorem DirichletTransform.norm_eval_carlsonPowerPolynomial_le (n : ℕ) (z : ι → ℂ) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    ‖(carlsonPowerPolynomial n z).eval (fun i ↦ (u i : ℂ))‖ ≤
      (∑ i, ‖z i‖) ^ n := by sorry
