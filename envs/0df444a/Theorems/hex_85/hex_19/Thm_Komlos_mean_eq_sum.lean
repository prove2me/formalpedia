-- Prove2me | Theorems.hex_85.hex_19.Thm_Komlos_mean_eq_sum
-- name    : Komlos.mean_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:37:21.312811+00:00
-- url     : https://prove2.me/theorems/851953b4-6793-4f21-ab5d-0f4ebc7f333f
-- title:
--   Komlos: mean eq sum
-- statement:
--   The Komlos construction uses the mean eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L42-L44
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L42-L44

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.mean_eq_sum [AddCommGroup E] [Module ℝ E] {P : E →₀ ℝ} {s : Finset E} (h : P.support ⊆ s) :
    mean P = ∑ x ∈ s, P x • x := by sorry
