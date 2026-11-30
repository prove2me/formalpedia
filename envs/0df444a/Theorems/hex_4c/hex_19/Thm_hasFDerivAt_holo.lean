-- Prove2me | Theorems.hex_4c.hex_19.Thm_hasFDerivAt_holo
-- name    : hasFDerivAt_holo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:36.77715+00:00
-- url     : https://prove2.me/theorems/4c19e1ea-265f-5c89-92c9-d2e1af81480d
-- title:
--   has FDeriv At holo: has FDeriv At holo
-- statement:
--   The real derivative of a holomorphic map.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7131-L7133
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7131-L7133

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem hasFDerivAt_holo {G : ℂ → ℂ} {c y : ℂ} (h : HasDerivAt G c y) :
    HasFDerivAt G ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ) y := by sorry
