-- Prove2me | Theorems.hex_c7.hex_66.Thm_SeveralComplexVariables_cauchyKernel_update
-- name    : SeveralComplexVariables.cauchyKernel_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:16.625275+00:00
-- url     : https://prove2.me/theorems/c7664189-d989-4ecd-b27e-9c8b66a77eed
-- title:
--   Several Complex Variables: cauchy Kernel update
-- statement:
--   Isolate one factor of the Cauchy kernel.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L65-L74
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L65-L74

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem SeveralComplexVariables.cauchyKernel_update (m : Fin d → ℕ) (w z : Fin d → ℂ) (i : Fin d) (v : ℂ) :
    cauchyKernel m (update w i v) z =
      (∏ j ∈ Finset.univ.erase i, (z j - w j)⁻¹ ^ (m j + 1)) *
        (z i - v)⁻¹ ^ (m i + 1) := by sorry
