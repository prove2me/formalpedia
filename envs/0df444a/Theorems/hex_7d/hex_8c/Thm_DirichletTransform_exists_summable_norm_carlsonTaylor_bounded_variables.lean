-- Prove2me | Theorems.hex_7d.hex_8c.Thm_DirichletTransform_exists_summable_norm_carlsonTaylor_bounded_variables
-- name    : DirichletTransform.exists_summable_norm_carlsonTaylor_bounded_variables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:30.785497+00:00
-- url     : https://prove2.me/theorems/7d8c08ff-2687-4dab-be68-78a8f5ac3529
-- title:
--   Dirichlet Transform: exists summable norm carlson Taylor bounded variables
-- statement:
--   A normally convergent majorant for the Taylor construction on compact parameter
--   sets and bounded node vectors. The only radius restriction is `q * r < 1`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean#L96-L172
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean#L96-L172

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

theorem DirichletTransform.exists_summable_norm_carlsonTaylor_bounded_variables
    {K : Set (ι → ℂ)} (hK : IsCompact K) {a : ℕ → ℂ}
    {C q r : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hr : 0 ≤ r) (hqr : q * r < 1)
    (ha : ∀ n, ‖a n‖ ≤ C * q ^ n) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n b, b ∈ K → ∀ z : ι → ℂ,
      (∀ i, ‖z i‖ ≤ r) → ‖a n * regCarlsonR n z b‖ ≤ M n := by sorry
