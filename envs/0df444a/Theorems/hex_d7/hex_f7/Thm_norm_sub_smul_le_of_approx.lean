-- Prove2me | Theorems.hex_d7.hex_f7.Thm_norm_sub_smul_le_of_approx
-- name    : norm_sub_smul_le_of_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:35:10.348313+00:00
-- url     : https://prove2.me/theorems/d7f728db-b7d3-59b9-a605-8344cbd9ad0f
-- title:
--   norm sub smul le of approx: norm sub smul le of approx
-- statement:
--   Comparison of `V - z` on `F` with `U - z` on `E`, when `ι V π + (1 - ι π)` is
--   `ε`-close to `U`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6040-L6062
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6040-L6062

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [CompleteSpace E] [FiniteDimensional ℂ F]

theorem norm_sub_smul_le_of_approx {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x)
    (V : F →L[ℂ] F) (U : E →L[ℂ] E) {ε : ℝ}
    (h : ‖ι ∘L V ∘L π + (1 - ι ∘L π) - U‖ ≤ ε) (z : ℂ) (y : F) :
    ‖(U - z • 1) (ι y)‖ ≤ ‖(V - z • 1) y‖ + ε * ‖y‖ ∧
      ‖(V - z • 1) y‖ ≤ ‖(U - z • 1) (ι y)‖ + ε * ‖y‖ := by sorry
