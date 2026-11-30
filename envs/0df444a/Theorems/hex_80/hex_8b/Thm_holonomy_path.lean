-- Prove2me | Theorems.hex_80.hex_8b.Thm_holonomy_path
-- name    : holonomy_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:55.637403+00:00
-- url     : https://prove2.me/theorems/808b7836-eecf-41f0-af41-b2e66b4fdc99
-- title:
--   holonomy path: holonomy path
-- statement:
--   For `F` holomorphic and injective on the unit disk, `k > 0` and
--   `0 < b < 1`: the path `r ↦ U_{r,k}` is an admissible positive unitary path on `[0, b]` with
--   generator `L_{r,k}`, its integrated trace is `∫₀ᵇ tr L_{r,k} dr = (k²/2) |F(b𝔻)|`, and all
--   spectral tails `τ_m(L_{r,k})`, `m ≥ 1`, `r > 0`, are positive.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1284-L1310
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1284-L1310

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

theorem holonomy_path {F : ℂ → ℂ} (hG : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn F (ball 0 1)) (hk : 0 < k) {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) :
    IsAdmissiblePath b (holU F k) ∧
      (∀ r ∈ Icc 0 b, generator (holU F k) b r = holL F k r) ∧
      (∫⁻ r in Icc 0 b, posTrace (holL F k r)) =
        ENNReal.ofReal (k ^ 2 / 2) * volume (F '' ball 0 b) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ r ∈ Ioc 0 b, 0 < spectralTail m (holL F k r) := by sorry
