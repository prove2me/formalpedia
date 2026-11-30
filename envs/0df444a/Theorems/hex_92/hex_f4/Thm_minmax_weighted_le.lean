-- Prove2me | Theorems.hex_92.hex_f4.Thm_minmax_weighted_le
-- name    : minmax_weighted_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:58.286245+00:00
-- url     : https://prove2.me/theorems/92f40eb9-a55f-4f3e-879f-4e89fb43a3f3
-- title:
--   minmax weighted le: minmax weighted le
-- statement:
--   Lower comparison: weighted min–max values on the disk are at most the Dirichlet
--   eigenvalues of `G(𝔻)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8550-L8580
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8550-L8580

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {R0 : ℝ} {G : ℂ → ℂ}

theorem minmax_weighted_le (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) (j : ℕ) :
    minmax (testFunctions (ball 0 1)) (wRayleigh (confWeight G)) j ≤
      dirichletEigenvalue (G '' ball 0 1) j := by sorry
