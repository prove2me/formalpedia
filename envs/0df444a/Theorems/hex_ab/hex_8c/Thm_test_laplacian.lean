-- Prove2me | Theorems.hex_ab.hex_8c.Thm_test_laplacian
-- name    : test_laplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:23.476213+00:00
-- url     : https://prove2.me/theorems/ab8c3db8-2aca-57c1-afea-bfbe86a64235
-- title:
--   test laplacian: test laplacian
-- statement:
--   The Laplacian of a test function is a test function.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8368-L8381
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8368-L8381

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {ψ : ℂ → ℝ}

theorem test_laplacian (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    Laplacian.laplacian ψ ∈ testFunctions (ball (0 : ℂ) 1) := by sorry
