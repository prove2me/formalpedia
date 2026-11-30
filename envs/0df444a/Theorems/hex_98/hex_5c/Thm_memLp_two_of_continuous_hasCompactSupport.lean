-- Prove2me | Theorems.hex_98.hex_5c.Thm_memLp_two_of_continuous_hasCompactSupport
-- name    : memLp_two_of_continuous_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:56.979861+00:00
-- url     : https://prove2.me/theorems/985c6e24-089d-57ba-bb12-54a5261b52b8
-- title:
--   mem Lp two of continuous has Compact Support: mem Lp two of continuous has Compact Support
-- statement:
--   The mem Lp two of continuous has Compact Support construction uses the mem Lp two of continuous has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4326-L4328
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4326-L4328

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem memLp_two_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {g : ℂ → E} (hg : Continuous g) (hgc : HasCompactSupport g) : MemLp g 2 := by sorry
