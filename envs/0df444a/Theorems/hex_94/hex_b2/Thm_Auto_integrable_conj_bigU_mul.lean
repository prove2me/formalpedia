-- Prove2me | Theorems.hex_94.hex_b2.Thm_Auto_integrable_conj_bigU_mul
-- name    : Auto.integrable_conj_bigU_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:15:27.090128+00:00
-- url     : https://prove2.me/theorems/94b2238f-5f7b-4318-8cb2-5a1017fbf259
-- title:
--   Auto: integrable conj big U mul
-- statement:
--   The Auto construction uses the integrable conj big U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1242-L1260
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1242-L1260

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

theorem Auto.integrable_conj_bigU_mul (hf : ∀ n, MeasureTheory.MemLp (f n) 4 μ) (s : ℕ)
    (i j : Fin M) :
    MeasureTheory.Integrable
      (fun x ↦ conj (bigU f s x) * (f i x * conj (f j x))) μ := by sorry
