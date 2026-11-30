-- Prove2me | Theorems.hex_d5.hex_70.Thm_fderiv_fbWave
-- name    : fderiv_fbWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:19.813489+00:00
-- url     : https://prove2.me/theorems/d57012c2-301a-5989-b00e-dfedf77d0ded
-- title:
--   fderiv fb Wave: fderiv fb Wave
-- statement:
--   Derivative of a Fourier–Bessel wave:
--   `D fbWave_n(z) w = -(ik/2)(w fbWave_{n-1}(z) + w̄ fbWave_{n+1}(z))`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1993-L1998
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1993-L1998

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fderiv_fbWave (k : ℝ) (n : ℤ) (z w : ℂ) :
    fderiv ℝ (fbWave k n) z w =
      -(I * k / 2) * (w * fbWave k (n - 1) z + conj w * fbWave k (n + 1) z) := by sorry
