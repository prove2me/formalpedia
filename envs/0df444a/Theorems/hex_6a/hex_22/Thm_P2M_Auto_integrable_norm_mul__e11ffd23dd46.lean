-- Prove2me | Theorems.hex_6a.hex_22.Thm_P2M_Auto_integrable_norm_mul__e11ffd23dd46
-- name    : P2M_Auto_integrable_norm_mul__e11ffd23dd46
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:04:01.701962+00:00
-- url     : https://prove2.me/theorems/6a220fb9-c27d-5ffe-a2aa-b6bbc510ab72
-- title:
--   P2 M Auto integrable norm mul  e11ffd23dd46: P2 M Auto integrable norm mul  e11ffd23dd46
-- statement:
--   A product of four norms of members of `L^4` is integrable.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L927-L932
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L927-L932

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

theorem P2M_Auto_integrable_norm_mul__e11ffd23dd46 {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j k l : Fin N) :
    Integrable (fun x ↦ ‖f i x‖ * ‖f j x‖ * (‖f k x‖ * ‖f l x‖)) μ := by sorry

alias «Auto».«integrable_norm_mul₄» := P2M_Auto_integrable_norm_mul__e11ffd23dd46
