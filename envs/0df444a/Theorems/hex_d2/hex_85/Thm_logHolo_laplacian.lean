-- Prove2me | Theorems.hex_d2.hex_85.Thm_logHolo_laplacian
-- name    : logHolo_laplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:45.476817+00:00
-- url     : https://prove2.me/theorems/d285aec2-cba3-4041-8cfb-0bcb8a5aed44
-- title:
--   log Holo laplacian: log Holo laplacian
-- statement:
--   `logHolo` is harmonic on `B(c, r)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5730-L5735
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5730-L5735

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}

theorem logHolo_laplacian (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) :
    Laplacian.laplacian (logHolo G a c) w = 0 := by sorry
