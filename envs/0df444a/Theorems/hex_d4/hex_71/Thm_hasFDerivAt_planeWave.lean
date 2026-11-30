-- Prove2me | Theorems.hex_d4.hex_71.Thm_hasFDerivAt_planeWave
-- name    : hasFDerivAt_planeWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:54.734237+00:00
-- url     : https://prove2.me/theorems/d471476a-7a79-5444-b782-7b3e1c1a2938
-- title:
--   has FDeriv At plane Wave: has FDeriv At plane Wave
-- statement:
--   The has FDeriv At plane Wave construction uses the has FDeriv At plane Wave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4506-L4508
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4506-L4508

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem hasFDerivAt_planeWave (ξ z : ℂ) :
    HasFDerivAt (planeWave ξ) (planeWave ξ z • pwL ξ) z := by sorry
