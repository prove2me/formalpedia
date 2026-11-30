-- Prove2me | Theorems.hex_71.hex_7a.Thm_Auto_integrable_sq_bigH_term
-- name    : Auto.integrable_sq_bigH_term
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:37:13.96913+00:00
-- url     : https://prove2.me/theorems/717a27a3-2faf-48d6-88ff-ea9750efde89
-- title:
--   Auto: integrable sq big H term
-- statement:
--   The Auto construction uses the integrable sq big H term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2181-L2185
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2181-L2185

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

theorem Auto.integrable_sq_bigH_term {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j : Fin N) :
    Integrable (fun x ↦ ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 *
      (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x))).re) μ := by sorry
