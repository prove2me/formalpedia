-- Prove2me | Theorems.hex_64.hex_b7.Thm_UnitaryProducts_PaperProof_Spin_derivative_power_remainder
-- name    : UnitaryProducts.PaperProof.Spin.derivative_power_remainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:26.40051+00:00
-- url     : https://prove2.me/theorems/64b71461-0fe6-5f7b-8937-f9fc868e1dd8
-- title:
--   Spin: derivative power remainder
-- statement:
--   Integrating a derivative estimate raises its power by one. This is the
--   one-variable specialization of Mathlib's integral remainder estimate.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinRemainders.lean#L19-L37
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinRemainders.lean#L19-L37

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin

theorem UnitaryProducts.PaperProof.Spin.derivative_power_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (n : ℕ)
    (hdf : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ f x)
    (hd : deriv f =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ n)) :
    (fun x : ℝ ↦ f x - f 0) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (n + 1)) := by sorry
