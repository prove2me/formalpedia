-- Prove2me | Theorems.hex_a9.hex_28.Thm_memLp_two_Ioc_of_continuous
-- name    : memLp_two_Ioc_of_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:49.287253+00:00
-- url     : https://prove2.me/theorems/a9280eee-b7e2-5874-8956-be529295b5cf
-- title:
--   mem Lp two Ioc of continuous: mem Lp two Ioc of continuous
-- statement:
--   The mem Lp two Ioc of continuous construction uses the mem Lp two Ioc of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2183-L2188
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2183-L2188

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem memLp_two_Ioc_of_continuous {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by sorry
