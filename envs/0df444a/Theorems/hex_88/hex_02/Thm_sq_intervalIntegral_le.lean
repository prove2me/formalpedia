-- Prove2me | Theorems.hex_88.hex_02.Thm_sq_intervalIntegral_le
-- name    : sq_intervalIntegral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:39:15.388395+00:00
-- url     : https://prove2.me/theorems/88022937-f296-50f9-9007-21c36f709433
-- title:
--   sq interval Integral le: sq interval Integral le
-- statement:
--   Cauchy–Schwarz on an interval: `(∫₀ᵇ g)² ≤ b ∫₀ᵇ g²` for continuous `g`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2698-L2721
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2698-L2721

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem sq_intervalIntegral_le {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..b, g t) ^ 2 ≤ b * ∫ t in (0 : ℝ)..b, g t ^ 2 := by sorry
