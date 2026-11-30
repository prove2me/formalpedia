-- Prove2me | Theorems.hex_5c.hex_6c.Thm_diagSum_holA
-- name    : diagSum_holA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:34.271598+00:00
-- url     : https://prove2.me/theorems/5c6c1e2e-c7f6-50a0-b7ec-912cf5b909b2
-- title:
--   diag Sum hol A: diag Sum hol A
-- statement:
--   The diagonal sums of `A_r`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L139-L155
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L139-L155

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem diagSum_holA (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {n : ℕ} (v : Fin n → L2N) :
    diagSum (holA G k r) v = ENNReal.ofReal
      (∫ θ in (0 : ℝ)..(2 * π), jac G r θ * ∑ i, ‖holW G k r θ (v i) 0‖ ^ 2) := by sorry
