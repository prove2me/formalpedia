-- Prove2me | Theorems.hex_d8.hex_bd.Thm_Auto_continuous_bigVphase_of
-- name    : Auto.continuous_bigVphase_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:16:31.547113+00:00
-- url     : https://prove2.me/theorems/d8bd28a4-2e21-5419-9eb8-7034c25e3143
-- title:
--   Auto: continuous big Vphase of
-- statement:
--   The Auto construction uses the continuous big Vphase of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3083-L3100
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3083-L3100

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
omit [MeasurableSpace α]

theorem Auto.continuous_bigVphase_of {N : ℕ} {β : Type*} [TopologicalSpace β]
    (f : Fin N → β → ℂ) (hf : ∀ n, Continuous (f n)) (θ : ℝ) :
    Continuous fun x ↦ bigVphase f θ x := by sorry
