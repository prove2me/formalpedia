-- Prove2me | Theorems.hex_b5.hex_3b.Thm_fbWave_eqOn_zero_step
-- name    : fbWave_eqOn_zero_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:23.401172+00:00
-- url     : https://prove2.me/theorems/b53b5402-d32f-532c-ba53-a6614dfeb865
-- title:
--   fb Wave eq On zero step: fb Wave eq On zero step
-- statement:
--   If `fbWave k m` vanishes on an open set, so do `fbWave k (m - 1)` and `fbWave k (m + 1)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2004-L2030
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2004-L2030

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fbWave_eqOn_zero_step {k : ℝ} (hk : k ≠ 0) {V : Set ℂ} (hV : IsOpen V) {m : ℤ}
    (hm : ∀ z ∈ V, fbWave k m z = 0) :
    (∀ z ∈ V, fbWave k (m - 1) z = 0) ∧ (∀ z ∈ V, fbWave k (m + 1) z = 0) := by sorry
