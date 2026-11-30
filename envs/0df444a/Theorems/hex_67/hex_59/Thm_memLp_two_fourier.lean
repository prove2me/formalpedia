-- Prove2me | Theorems.hex_67.hex_59.Thm_memLp_two_fourier
-- name    : memLp_two_fourier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:03.006133+00:00
-- url     : https://prove2.me/theorems/675954d4-f643-56c4-a9fc-bd3f572ba204
-- title:
--   mem Lp two fourier: mem Lp two fourier
-- statement:
--   The Fourier transform of an integrable square-integrable function is square integrable.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3845-L3879
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3845-L3879

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem memLp_two_fourier {K : ℂ → ℂ} (hK : Integrable K) (hK2 : MemLp K 2) :
    MemLp (𝓕 K) 2 := by sorry
