-- Prove2me | Theorems.hex_96.hex_16.Thm_unitary_of_linear_ode_Icc
-- name    : unitary_of_linear_ode_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:18:13.793238+00:00
-- url     : https://prove2.me/theorems/961625ed-890d-5be0-b90b-ecebbdd518f5
-- title:
--   unitary of linear ode Icc: unitary of linear ode Icc
-- statement:
--   **Unitarity.** If `C(t)` is skew-adjoint, the solution of `W' = C W`,
--   `W(0) = 1` on `[0, b]` is unitary.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L690-L735
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L690-L735

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem unitary_of_linear_ode_Icc {C : ℝ → E →L[ℂ] E} {b : ℝ} (hC : ContinuousOn C (Icc 0 b))
    (hskew : ∀ t ∈ Icc 0 b, star (C t) = -C t) {W : ℝ → E →L[ℂ] E} (hW0 : W 0 = 1)
    (hW : ∀ t ∈ Icc 0 b, HasDerivWithinAt W (C t * W t) (Icc 0 b) t) :
    ∀ t ∈ Icc 0 b, W t ∈ unitary (E →L[ℂ] E) := by sorry
