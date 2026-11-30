-- Prove2me | Theorems.hex_53.hex_b7.Thm_exists_unitary_path
-- name    : exists_unitary_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:56.829046+00:00
-- url     : https://prove2.me/theorems/53b78754-f245-5f32-be1d-869925d1e3de
-- title:
--   exists unitary path: exists unitary path
-- statement:
--   The path `V' = i V A`, `V(0) = 1`, for a continuous self-adjoint family `A`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3272-L3297
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3272-L3297

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_unitary_path {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {A : ℝ → F →L[ℂ] F} {b : ℝ} (hb : 0 ≤ b) (hAc : ContinuousOn A (Icc 0 b))
    (hAs : ∀ t ∈ Icc 0 b, IsSelfAdjoint (A t)) :
    ∃ V : ℝ → F →L[ℂ] F, V 0 = 1 ∧ (∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) ∧
      ∀ t ∈ Icc 0 b, HasDerivWithinAt V (I • (V t * A t)) (Icc 0 b) t := by sorry
