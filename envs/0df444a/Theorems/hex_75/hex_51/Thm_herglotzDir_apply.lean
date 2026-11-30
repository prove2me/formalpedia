-- Prove2me | Theorems.hex_75.hex_51.Thm_herglotzDir_apply
-- name    : herglotzDir_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:50:03.10281+00:00
-- url     : https://prove2.me/theorems/7551f52e-c6ba-4cce-baf5-84eb1e30dd5e
-- title:
--   herglotz Dir apply: herglotz Dir apply
-- statement:
--   The herglotz Dir apply construction uses the herglotz Dir apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1896-L1902
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1896-L1902

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotzDir_apply (k : ℝ) (a : CircFun) (z : ℂ) (x : AddCircle (2 * π)) :
    herglotzDir k a z x = a x * cexp (herglotzPhase k z x) := by sorry
