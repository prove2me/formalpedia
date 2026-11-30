-- Prove2me | Theorems.hex_4a.hex_13.Thm_memLp_greenPotD
-- name    : memLp_greenPotD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:34.477673+00:00
-- url     : https://prove2.me/theorems/4a1395fe-306c-5f07-aad1-44486d4ed3b6
-- title:
--   mem Lp green Pot D: mem Lp green Pot D
-- statement:
--   The mem Lp green Pot D construction uses the mem Lp green Pot D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L107-L112
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L107-L112

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem memLp_greenPotD {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) (hfm : StronglyMeasurable f) :
    MemLp (greenPotD f) 2 (volume.restrict (ball (0 : ℂ) 1)) := by sorry
