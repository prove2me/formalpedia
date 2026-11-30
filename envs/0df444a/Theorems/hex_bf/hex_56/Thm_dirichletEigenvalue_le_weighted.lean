-- Prove2me | Theorems.hex_bf.hex_56.Thm_dirichletEigenvalue_le_weighted
-- name    : dirichletEigenvalue_le_weighted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:47.306398+00:00
-- url     : https://prove2.me/theorems/bf56bc48-6b31-53d5-ac7d-6cf87ae96550
-- title:
--   dirichlet Eigenvalue le weighted: dirichlet Eigenvalue le weighted
-- statement:
--   Upper comparison: the Dirichlet eigenvalues of `G(𝔻)` are at most the weighted min–max
--   values on the disk.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8584-L8620
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8584-L8620

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {R0 : ℝ} {G : ℂ → ℂ}

theorem dirichletEigenvalue_le_weighted (hR0 : 1 < R0) (hG : DifferentiableOn ℂ G (ball 0 R0))
    (hinj : InjOn G (ball 0 R0)) (j : ℕ) :
    dirichletEigenvalue (G '' ball 0 1) j ≤
      minmax (testFunctions (ball 0 1)) (wRayleigh (confWeight G)) j := by sorry
