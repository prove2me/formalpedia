-- Prove2me | Theorems.hex_99.hex_cc.Thm_Komlos_mean_smul
-- name    : Komlos.mean_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:58:52.577325+00:00
-- url     : https://prove2.me/theorems/99cca553-16a7-4d6c-8e3e-b86e2f7b06d4
-- title:
--   Komlos: mean smul
-- statement:
--   The Komlos construction uses the mean smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L52-L54
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L52-L54

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.mean_smul [AddCommGroup E] [Module ℝ E] (c : ℝ) (P : E →₀ ℝ) :
    mean (c • P) = c • mean P := by sorry
