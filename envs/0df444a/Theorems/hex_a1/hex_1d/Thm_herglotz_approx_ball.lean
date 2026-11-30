-- Prove2me | Theorems.hex_a1.hex_1d.Thm_herglotz_approx_ball
-- name    : herglotz_approx_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:47.706434+00:00
-- url     : https://prove2.me/theorems/a11d8c6d-04f5-5e85-91b9-2e5e8a733ae0
-- title:
--   herglotz approx ball: herglotz approx ball
-- statement:
--   **Herglotz approximation on a disk.** A solution of the Helmholtz equation `Δψ + k²ψ = 0`
--   (`k ≠ 0`) on the disk `B(0, R)` is approximated, together with its first derivatives, uniformly on
--   `B̄(0, R')` (`R' < R`) by Herglotz wave functions.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2566-L2720
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2566-L2720

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem herglotz_approx_ball (hk : k ≠ 0) (hψ : IsHelmholtzOn k ψ (ball 0 R)) {R' : ℝ}
    (hR' : R' < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : CircFun, ∀ z ∈ closedBall (0 : ℂ) R',
      ‖herglotzWave k a z - ψ z‖ < ε ∧ ‖fderiv ℝ (herglotzWave k a) z - fderiv ℝ ψ z‖ < ε := by sorry
