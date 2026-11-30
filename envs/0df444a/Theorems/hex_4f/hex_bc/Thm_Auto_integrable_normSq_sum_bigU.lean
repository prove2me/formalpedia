-- Prove2me | Theorems.hex_4f.hex_bc.Thm_Auto_integrable_normSq_sum_bigU
-- name    : Auto.integrable_normSq_sum_bigU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:52:33.806459+00:00
-- url     : https://prove2.me/theorems/4fbc2fc6-9e07-58db-a438-983366cfa506
-- title:
--   Auto: integrable norm Sq sum big U
-- statement:
--   The Auto construction uses the integrable norm Sq sum big U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1835-L1844
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1835-L1844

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
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate

theorem Auto.integrable_normSq_sum_bigU {α : Type*} [MeasurableSpace α] {M : ℕ} {μ : Measure α}
    {f : Fin M → α → ℂ} (hf : ∀ n, MemLp (f n) 4 μ) (L : ℕ) :
    Integrable (fun x ↦ ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2) μ := by sorry
