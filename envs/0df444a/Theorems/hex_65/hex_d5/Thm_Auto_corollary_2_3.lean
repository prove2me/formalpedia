-- Prove2me | Theorems.hex_65.hex_d5.Thm_Auto_corollary_2_3
-- name    : Auto.corollary_2_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:03.103981+00:00
-- url     : https://prove2.me/theorems/65d54bef-d885-514a-b6ce-f2e651a89949
-- title:
--   Auto: corollary 2 3
-- statement:
--   **Corollary 2.3**: under the extra cancellation (2.9) the logarithmic loss disappears,
--   `‖V‖_2^2 ≤ 4 ‖S‖_4^4`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2834-L2850
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2834-L2850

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

theorem Auto.corollary_2_3 {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) :
    ∫ x, bigV f x ^ 2 ∂μ ≤ 4 * pow4S μ f := by sorry
