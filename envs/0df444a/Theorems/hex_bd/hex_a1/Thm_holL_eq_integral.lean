-- Prove2me | Theorems.hex_bd.hex_a1.Thm_holL_eq_integral
-- name    : holL_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:54.33723+00:00
-- url     : https://prove2.me/theorems/bda12bf0-8952-56fa-aa20-91f9566a37bd
-- title:
--   hol L eq integral: hol L eq integral
-- statement:
--   `L_{r,k} = (k²/2) ∫₀^{2π} J(r,θ) a_r(θ) ⊗ a_r(θ) dθ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L964-L980
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L964-L980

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

theorem holL_eq_integral (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    holL G k r = ((k ^ 2 / 2 : ℝ) : ℂ) •
      ∫ θ in (0 : ℝ)..(2 * π), ((jac G r θ : ℝ) : ℂ) • rankOne (holVec G k r θ) := by sorry
