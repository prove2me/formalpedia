-- Prove2me | Theorems.hex_ad.hex_b9.Thm_exists_linear_ode_Icc
-- name    : exists_linear_ode_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:17:05.548632+00:00
-- url     : https://prove2.me/theorems/adb9ea5f-62c9-556b-b059-5048f8beeef3
-- title:
--   exists linear ode Icc: exists linear ode Icc
-- statement:
--   **Existence on `[0, b]`.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L627-L640
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L627-L640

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

theorem exists_linear_ode_Icc {C : ℝ → 𝔸} {b : ℝ} (hb : 0 ≤ b) (hC : ContinuousOn C (Icc 0 b)) :
    ∃ W : ℝ → 𝔸, W 0 = 1 ∧ ∀ t ∈ Icc 0 b, HasDerivAt W (C t * W t) t := by sorry
