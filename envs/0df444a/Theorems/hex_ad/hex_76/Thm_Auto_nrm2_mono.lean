-- Prove2me | Theorems.hex_ad.hex_76.Thm_Auto_nrm2_mono
-- name    : Auto.nrm2_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:20:33.699163+00:00
-- url     : https://prove2.me/theorems/ad76e765-e14f-5df5-9829-d3617c1c8959
-- title:
--   Auto: nrm2 mono
-- statement:
--   Monotonicity of the `L²` norm under a pointwise bound.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3181-L3188
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3181-L3188

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.nrm2_mono {μ : Measure α} {a b : α → ℝ} (hb : Integrable (fun x ↦ b x ^ 2) μ)
    (h : ∀ x, |a x| ≤ b x) : nrm2 μ a ≤ nrm2 μ b := by sorry
