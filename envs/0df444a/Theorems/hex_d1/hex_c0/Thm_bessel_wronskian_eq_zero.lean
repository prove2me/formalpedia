-- Prove2me | Theorems.hex_d1.hex_c0.Thm_bessel_wronskian_eq_zero
-- name    : bessel_wronskian_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:57.008832+00:00
-- url     : https://prove2.me/theorems/d1c0423d-1429-54bb-9744-e4b43d6974b8
-- title:
--   bessel wronskian eq zero: bessel wronskian eq zero
-- statement:
--   The Wronskian of two solutions of Bessel's equation vanishes when both solutions stay bounded
--   with their derivatives near `0`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1422-L1469
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1422-L1469

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter Topology

theorem bessel_wronskian_eq_zero {k : ℝ} {n : ℤ} {R : ℝ} {f f' g g' : ℝ → ℂ}
    (hf : IsBesselSol k n R f f') (hg : IsBesselSol k n R g g') {M : ℝ}
    (hfM : ∀ ρ ∈ Ioo 0 R, ‖f ρ‖ ≤ M ∧ ‖f' ρ‖ ≤ M) (hgM : ∀ ρ ∈ Ioo 0 R, ‖g ρ‖ ≤ M ∧ ‖g' ρ‖ ≤ M) :
    ∀ ρ ∈ Ioo 0 R, f ρ * g' ρ - f' ρ * g ρ = 0 := by sorry
