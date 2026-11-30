-- Prove2me | Theorems.hex_77.hex_88.Thm_SeveralComplexVariables_hasSum_multiIndex_cauchyKernel
-- name    : SeveralComplexVariables.hasSum_multiIndex_cauchyKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:42.891385+00:00
-- url     : https://prove2.me/theorems/77888468-207e-48f1-9a54-1ba6b0f3c598
-- title:
--   Several Complex Variables: has Sum multi Index cauchy Kernel
-- statement:
--   The ungrouped multi-index geometric expansion of the Cauchy kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L46-L79
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L46-L79

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.hasSum_multiIndex_cauchyKernel {z c h : Fin d → ℂ}
    (hz : ∀ i, z i ≠ c i) (hh : ∀ i, ‖h i‖ < ‖z i - c i‖) :
    HasSum (fun m : Fin d → ℕ => (∏ i, h i ^ m i) * cauchyKernel m c z)
      (∏ i, (z i - (c + h) i)⁻¹) := by sorry
