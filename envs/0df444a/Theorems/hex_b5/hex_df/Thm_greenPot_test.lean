-- Prove2me | Theorems.hex_b5.hex_df.Thm_greenPot_test
-- name    : greenPot_test
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:56:22.226284+00:00
-- url     : https://prove2.me/theorems/b5df843b-c0bc-51e8-bd8b-56c37b3d3d4a
-- title:
--   green Pot test: green Pot test
-- statement:
--   Green potentials of test functions.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8258-L8271
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8258-L8271

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {q : ℂ → ℝ}

theorem greenPot_test (hq : q ∈ testFunctions (ball (0 : ℂ) 1)) :
    DiskNice (greenPot q) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Laplacian.laplacian (greenPot q) z = -q z) ∧
      ∀ w, greenPotD q w = greenPot q w := by sorry
