-- Prove2me | Theorems.hex_5a.hex_0c.Thm_normSq_identity
-- name    : normSq_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:14.030705+00:00
-- url     : https://prove2.me/theorems/5a0cec07-d9f9-529f-86a4-46513b806c0c
-- title:
--   norm Sq identity: norm Sq identity
-- statement:
--   The key identity `|1 - ā z|² - |z - a|² = (1 - |a|²)(1 - |z|²)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2188-L2192
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2188-L2192

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem normSq_identity (a z : ℂ) :
    normSq (1 - (starRingEnd ℂ) a * z) - normSq (z - a) =
      (1 - normSq a) * (1 - normSq z) := by sorry
