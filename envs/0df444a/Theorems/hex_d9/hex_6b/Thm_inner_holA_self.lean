-- Prove2me | Theorems.hex_d9.hex_6b.Thm_inner_holA_self
-- name    : inner_holA_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:36.75016+00:00
-- url     : https://prove2.me/theorems/d96b2474-c7b5-5904-8450-18f5ea7b0b36
-- title:
--   inner hol A self: inner hol A self
-- statement:
--   The quadratic form of `A_r` is real: `⟪z, A_r z⟫ = ∫₀^{2π} J(r,θ) |(W_r(θ) z)₀|² dθ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1235-L1250
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1235-L1250

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)

theorem inner_holA_self {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (z : L2N) :
    ⟪z, holA G k r z⟫_ℂ =
      ((∫ θ in (0 : ℝ)..(2 * π), jac G r θ * ‖holW G k r θ z 0‖ ^ 2 : ℝ) : ℂ) := by sorry
