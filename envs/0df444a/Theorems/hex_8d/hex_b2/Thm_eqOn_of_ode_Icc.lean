-- Prove2me | Theorems.hex_8d.hex_b2.Thm_eqOn_of_ode_Icc
-- name    : eqOn_of_ode_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:45:51.097659+00:00
-- url     : https://prove2.me/theorems/8db28dce-9444-5200-8d79-0d3141e1e48c
-- title:
--   eq On of ode Icc: eq On of ode Icc
-- statement:
--   Uniqueness for Lipschitz ODEs on `[0, b]`, with derivatives taken within `[0, b]`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L590-L604
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L590-L604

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

theorem eqOn_of_ode_Icc {v : ℝ → 𝔸 → 𝔸} {K : NNReal} {b : ℝ}
    (hv : ∀ t ∈ Icc 0 b, LipschitzWith K (v t)) {W V : ℝ → 𝔸}
    (hW : ∀ t ∈ Icc 0 b, HasDerivWithinAt W (v t (W t)) (Icc 0 b) t)
    (hV : ∀ t ∈ Icc 0 b, HasDerivWithinAt V (v t (V t)) (Icc 0 b) t) (h0 : W 0 = V 0) :
    EqOn W V (Icc 0 b) := by sorry
