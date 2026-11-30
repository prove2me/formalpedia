-- Prove2me | Theorems.hex_51.hex_de.Thm_SeveralComplexVariables_hasFDerivAt_update_real
-- name    : SeveralComplexVariables.hasFDerivAt_update_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:49:34.142063+00:00
-- url     : https://prove2.me/theorems/51de09aa-5203-5f1e-bafb-80773b12359c
-- title:
--   Several Complex Variables: has FDeriv At update real
-- statement:
--   The real derivative of a coordinate slice is the restriction of the real derivative
--   to that coordinate's complex plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean#L45-L55
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyRiemann.lean#L45-L55

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem SeveralComplexVariables.hasFDerivAt_update_real {f : (ι → ℂ) → F} (z : ι → ℂ) (i : ι) (w : ℂ)
    (hf : DifferentiableAt ℝ f (update z i w)) :
    HasFDerivAt (fun v => f (update z i v))
      ((fderiv ℝ f (update z i w)).comp
        ((ContinuousLinearMap.single ℂ (fun _ : ι => ℂ) i).restrictScalars ℝ)) w := by sorry
