-- Prove2me | Theorems.hex_d5.hex_f2.Thm_norm_le_tsum_of_cf
-- name    : norm_le_tsum_of_cf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:08:07.295896+00:00
-- url     : https://prove2.me/theorems/d5f276e1-84b8-5255-a03d-2f80b6a4dc1c
-- title:
--   norm le tsum of cf: norm le tsum of cf
-- statement:
--   Bound on a function on the circle by the tail of the coefficients it shares with `b`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2465-L2480
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2465-L2480

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_le_tsum_of_cf {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ (sphere 0 1)) {N : ℕ} {b : ℤ → ℂ}
    (hb : Summable fun m => ‖b m‖)
    (hcf : ∀ m, cf (fun θ => Φ (cexp (θ * I))) m = if N < m.natAbs then b m else 0) (θ : ℝ) :
    ‖Φ (cexp (θ * I))‖ ≤ ∑' m : ℤ, if N < m.natAbs then ‖b m‖ else 0 := by sorry
