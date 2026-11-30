-- Prove2me | Theorems.hex_90.hex_55.Thm_conf_setup
-- name    : conf_setup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:11:46.014035+00:00
-- url     : https://prove2.me/theorems/90559502-b70d-5dfd-9c45-5ab2df513066
-- title:
--   conf setup: conf setup
-- statement:
--   The common setup: a holomorphic inverse of `G`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8531-L8543
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8531-L8543

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {R0 : ℝ} {G : ℂ → ℂ}

theorem conf_setup (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) :
    ∃ g : ℂ → ℂ, IsOpen (G '' ball 0 1) ∧ DifferentiableOn ℂ g (G '' ball 0 1) ∧
      MapsTo g (G '' ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) R0, g (G z) = z) ∧
      (∀ w ∈ G '' ball 0 1, G (g w) = w) := by sorry
