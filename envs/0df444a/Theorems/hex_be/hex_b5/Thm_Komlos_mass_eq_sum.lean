-- Prove2me | Theorems.hex_be.hex_b5.Thm_Komlos_mass_eq_sum
-- name    : Komlos.mass_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:31:33.601783+00:00
-- url     : https://prove2.me/theorems/beb5653f-28c6-41ea-a9da-ed5fc64ca8d1
-- title:
--   Komlos: mass eq sum
-- statement:
--   The Komlos construction uses the mass eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L38-L40
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L38-L40

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.mass_eq_sum {P : E →₀ ℝ} {s : Finset E} (h : P.support ⊆ s) :
    mass P = ∑ x ∈ s, P x := by sorry
