-- Prove2me | Theorems.hex_55.hex_19.Thm_DirichletTransform_exists_uniform_norm_invGamma_sum_add_nat
-- name    : DirichletTransform.exists_uniform_norm_invGamma_sum_add_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:34:38.327823+00:00
-- url     : https://prove2.me/theorems/5519fb7d-2c56-5f57-87ea-8f12cd36756a
-- title:
--   Dirichlet Transform: exists uniform norm inv Gamma sum add nat
-- statement:
--   Uniform factorial decay for reciprocal Gamma after sufficiently many shifts
--   of the total parameter on a compact set.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean#L74-L92
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/SharpEstimates.lean#L74-L92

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

theorem DirichletTransform.exists_uniform_norm_invGamma_sum_add_nat {K : Set (ι → ℂ)} (hK : IsCompact K) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ K, ∀ n : ℕ,
      ‖(Gamma ((∑ i, b i) + (n + m)))⁻¹‖ ≤ C / n.factorial := by sorry
