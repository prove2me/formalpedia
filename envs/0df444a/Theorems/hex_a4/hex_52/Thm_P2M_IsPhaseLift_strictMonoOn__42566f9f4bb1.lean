-- Prove2me | Theorems.hex_a4.hex_52.Thm_P2M_IsPhaseLift_strictMonoOn__42566f9f4bb1
-- name    : P2M_IsPhaseLift_strictMonoOn__42566f9f4bb1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:43.554719+00:00
-- url     : https://prove2.me/theorems/a452c557-fa3b-5e6c-b197-80ef992cc4dc
-- title:
--   P2 M Is Phase Lift strict Mono On  42566f9f4bb1: P2 M Is Phase Lift strict Mono On  42566f9f4bb1
-- statement:
--   The P2 M Is Phase Lift strict Mono On  42566f9f4bb1 construction uses the P2 M Is Phase Lift strict Mono On  42566f9f4bb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5304-L5314
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5304-L5314

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}

theorem P2M_IsPhaseLift_strictMonoOn__42566f9f4bb1 (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F} {b : ℝ}
    {lam : Fin n → ℝ → ℝ} (hl : IsPhaseLift V A b lam)
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (hAsp : ∀ t ∈ Ioo 0 b, ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, A t x⟫_ℂ) (k : Fin n) :
    StrictMonoOn (lam k) (Icc 0 b) := by sorry

alias «IsPhaseLift».«strictMonoOn'» := P2M_IsPhaseLift_strictMonoOn__42566f9f4bb1
