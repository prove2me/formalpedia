-- Prove2me | Theorems.hex_68.hex_e0.Thm_Auto_integrable_normSq_bigU
-- name    : Auto.integrable_normSq_bigU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:51:40.707602+00:00
-- url     : https://prove2.me/theorems/68e0c558-1e56-5dfb-95ed-7faf2dea121e
-- title:
--   Auto: integrable norm Sq big U
-- statement:
--   The Auto construction uses the integrable norm Sq big U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1278-L1284
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1278-L1284

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
variable {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}

theorem Auto.integrable_normSq_bigU (hf : ∀ n, MeasureTheory.MemLp (f n) 4 μ) (s : ℕ) :
    MeasureTheory.Integrable (fun x ↦ ‖bigU f s x‖ ^ 2) μ := by sorry
