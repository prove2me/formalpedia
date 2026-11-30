-- Prove2me | Theorems.hex_a4.hex_d4.Thm_Auto_integral_sq_bigVphase_le_of_extra
-- name    : Auto.integral_sq_bigVphase_le_of_extra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:12:34.21824+00:00
-- url     : https://prove2.me/theorems/a4d497fb-c4b0-5712-b837-51da0ea16f03
-- title:
--   Auto: integral sq big Vphase le of extra
-- statement:
--   **Corollary 2.3 for the phase-changed family**: the loss-free bound on `V(θ)`, uniform
--   in `θ`. This is the input to Lemma 4.2.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2880-L2892
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2880-L2892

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

theorem Auto.integral_sq_bigVphase_le_of_extra {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) (θ : ℝ) :
    ∫ x, bigVphase f θ x ^ 2 ∂μ ≤ 4 * pow4S μ f := by sorry
