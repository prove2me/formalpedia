-- Prove2me | Theorems.hex_7b.hex_7e.Thm_fbWave_exists_ne_zero
-- name    : fbWave_exists_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:53:06.009398+00:00
-- url     : https://prove2.me/theorems/7b7eddd0-fe2b-5bcb-a4e5-20e71bde5c3e
-- title:
--   fb Wave exists ne zero: fb Wave exists ne zero
-- statement:
--   `ρ ↦ fbWave k n ρ` does not vanish identically on `(0, R)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2049-L2068
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2049-L2068

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fbWave_exists_ne_zero {k : ℝ} (hk : k ≠ 0) (n : ℤ) {R : ℝ} (hR : 0 < R) :
    ∃ ρ ∈ Ioo 0 R, fbWave k n ρ ≠ 0 := by sorry
