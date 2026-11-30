-- Prove2me | Theorems.hex_c6.hex_3c.Thm_integral_sq_toLp
-- name    : integral_sq_toLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:12.179615+00:00
-- url     : https://prove2.me/theorems/c63c5a46-02f0-577d-ad84-3865ede30f3b
-- title:
--   integral sq to Lp: integral sq to Lp
-- statement:
--   The integral sq to Lp construction uses the integral sq to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6698-L6700
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6698-L6700

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem integral_sq_toLp {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) :
    ∫ x, (hf.toLp f) x ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) = ∫ x, f x ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) := by sorry
