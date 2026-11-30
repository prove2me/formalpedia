-- Prove2me | Theorems.hex_cf.hex_4e.Thm_eqOn_of_linear_ode_Icc
-- name    : eqOn_of_linear_ode_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:48:50.081375+00:00
-- url     : https://prove2.me/theorems/cf4ef994-16d4-5350-aa1d-238ede041ec0
-- title:
--   eq On of linear ode Icc: eq On of linear ode Icc
-- statement:
--   **Uniqueness.** Two solutions of `W' = C W` on `[0, b]` with the same
--   initial value agree.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L617-L624
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L617-L624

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
omit [CompleteSpace 𝔸]

theorem eqOn_of_linear_ode_Icc {C : ℝ → 𝔸} {b : ℝ} (hC : ContinuousOn C (Icc 0 b))
    {W V : ℝ → 𝔸}
    (hW : ∀ t ∈ Icc 0 b, HasDerivWithinAt W (C t * W t) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc 0 b, HasDerivWithinAt V (C t * V t) (Icc 0 b) t) (h0 : W 0 = V 0) :
    EqOn W V (Icc 0 b) := by sorry
