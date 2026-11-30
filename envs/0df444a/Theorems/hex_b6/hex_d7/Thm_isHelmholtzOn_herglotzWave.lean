-- Prove2me | Theorems.hex_b6.hex_d7.Thm_isHelmholtzOn_herglotzWave
-- name    : isHelmholtzOn_herglotzWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:44:13.341935+00:00
-- url     : https://prove2.me/theorems/b6d7be99-5afb-547f-9e46-a1f60288bd84
-- title:
--   is Helmholtz On herglotz Wave: is Helmholtz On herglotz Wave
-- statement:
--   Herglotz wave functions solve the Helmholtz equation `Δu + k²u = 0` on the whole plane.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1387-L1394
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1387-L1394

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem isHelmholtzOn_herglotzWave (k : ℝ) (a : CircFun) (Ω : Set ℂ) :
    IsHelmholtzOn k (herglotzWave k a) Ω := by sorry
