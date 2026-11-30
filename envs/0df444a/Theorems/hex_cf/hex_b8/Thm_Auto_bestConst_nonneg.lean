-- Prove2me | Theorems.hex_cf.hex_b8.Thm_Auto_bestConst_nonneg
-- name    : Auto.bestConst_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:54:40.680637+00:00
-- url     : https://prove2.me/theorems/cfb807d1-8d5b-5a40-87a9-d9d9d5cae6ad
-- title:
--   Auto: best Const nonneg
-- statement:
--   The Auto construction uses the best Const nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1351-L1353
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1351-L1353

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

theorem Auto.bestConst_nonneg {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : 0 ≤ bestConst μ f := by sorry
