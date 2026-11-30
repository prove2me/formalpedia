-- Prove2me | Theorems.hex_6d.hex_cf.Thm_DirichletTransform_IsRegCarlsonContinuation_option_zero
-- name    : DirichletTransform.IsRegCarlsonContinuation.option_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:33:49.309529+00:00
-- url     : https://prove2.me/theorems/6dcf564c-7c79-5bcc-ab6b-ec06ba512a5c
-- title:
--   Is Reg Carlson Continuation: option zero
-- statement:
--   Zero parameters may be deleted from any continued holomorphic average on a
--   disk (Carlson, Corollary 6.3-2), including exceptional values of the total parameter
--   in the regularized normalization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L98-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L98-L113

module
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.option_zero [Nonempty ι]
    {A : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R))
    {z : Option ι → ℂ} (hz : ‖fun i => z i - A‖ < R)
    {G : (Option ι → ℂ) → ℂ} {H : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonContinuation f z G) (hH : IsRegCarlsonContinuation f (z ∘ some) H)
    {b : Option ι → ℂ} (hb : b none = 0) : G b = H (b ∘ some) := by sorry
