-- Prove2me | Theorems.hex_78.hex_33.Thm_mob_mem_ball
-- name    : mob_mem_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:16.150619+00:00
-- url     : https://prove2.me/theorems/783379f8-f209-558a-9329-46ba214c830f
-- title:
--   mob mem ball: mob mem ball
-- statement:
--   The mob mem ball construction uses the mob mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2208-L2211
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2208-L2211

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem mob_mem_ball {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mob a z ∈ ball (0 : ℂ) 1 := by sorry
